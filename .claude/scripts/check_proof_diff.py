"""Lean の変更を点検する（ファイルは直さない）。

使い方（リポジトリの直下で）：
  python3 .claude/scripts/check_proof_diff.py              # まだコミットしていない変更を、最後のコミットと比べる
  python3 .claude/scripts/check_proof_diff.py --base origin/main

点検すること：
  1. 定理（theorem / lemma）の主張が変わっていないか（宣言の先頭から最初の `:=` までを比べる）
  2. 定理が消えていないか・増えていないか
  3. 足した行に sorry・admit・axiom・native_decide・unsafe・implemented_by がないか

注意：主張の比べ方は文字列の比較（空白は無視）なので、目安である。最終的な確認は
`lake build` と `lake env lean Audit.lean`（公理の監査）で行う。
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from collections import Counter

DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*"
    r"(theorem|lemma)[ \t]+([^\s(:{\[]+)",
    re.MULTILINE,
)
DANGER = re.compile(r"\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*axiom\s")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=False).stdout


def statements(text: str) -> dict[tuple[str, int], str]:
    """{(定理名, 同名の何番目か): 主張（空白を詰めた文字列）}"""
    out: dict[tuple[str, int], str] = {}
    seen: Counter[str] = Counter()
    for m in DECL.finditer(text):
        name = m.group(2)
        end = text.find(":=", m.end())
        stmt = text[m.start() : end if end != -1 else m.end()]
        out[(name, seen[name])] = " ".join(stmt.split())
        seen[name] += 1
    return out


def main() -> int:
    p = argparse.ArgumentParser(description="Lean の変更を点検する")
    p.add_argument("--base", default="HEAD", help="比べる元（既定：最後のコミット）")
    args = p.parse_args()

    if args.base == "HEAD":
        files = git("diff", "--name-only", "HEAD", "--", "*.lean").split()
        files += git("ls-files", "--others", "--exclude-standard", "--", "*.lean").split()
        diff = git("diff", "-U0", "HEAD", "--", "*.lean")
    else:
        files = git("diff", "--name-only", args.base, "--", "*.lean").split()
        diff = git("diff", "-U0", args.base, "--", "*.lean")
    if not files:
        print("Lean のファイルに変更はありません。")
        return 0

    problems = 0
    print(f"比べる元：{args.base}　変更された Lean のファイル：{len(files)} 個\n")

    print("== 1・2. 定理の主張")
    for f in files:
        old = statements(git("show", f"{args.base}:{f}"))
        try:
            new = statements(open(f, encoding="utf-8").read())
        except FileNotFoundError:
            new = {}
        for key in sorted(old.keys() | new.keys()):
            name = key[0] + (f"（同名の{key[1] + 1}番目）" if key[1] else "")
            if key not in new:
                print(f"  ✗ 消えた：{f} の {name}")
                problems += 1
            elif key not in old:
                print(f"  ・増えた：{f} の {name}")
            elif old[key] != new[key]:
                print(f"  ✗ 主張が変わった：{f} の {name}")
                print(f"      前：{old[key][:200]}")
                print(f"      後：{new[key][:200]}")
                problems += 1
    print()

    print("== 3. 足した行の危ない語（sorry・admit・axiom・native_decide・unsafe・implemented_by）")
    current = ""
    hits = 0
    for line in diff.splitlines():
        if line.startswith("+++ "):
            current = line[6:]
        elif line.startswith("+") and not line.startswith("+++"):
            code = line[1:].split("--", 1)[0]
            if DANGER.search(code):
                print(f"  ✗ {current}：{line[1:].strip()[:160]}")
                hits += 1
    if not hits:
        print("  なし")
    problems += hits

    print(f"\n要確認：{problems} 件（主張の変更・定理の削除・危ない語）")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
