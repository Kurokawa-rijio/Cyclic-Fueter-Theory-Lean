#!/usr/bin/env python3
"""リポジトリの数の単一情報源（D15）。

数える対象：
  modules       CFT/ 以下の .lean ファイルの数
  theorems      行頭が `theorem` / `lemma` の公開宣言の数（`private` は除く）
  aliases       CFT/ 以下の行頭が `alias` の数（Index.lean とそれ以外に分けて数える）
  audit_lines   Audit.lean の `#print axioms` の行数
  axioms        audit.txt の公理の組み合わせごとの件数（折り返された行をつないで数える）

使い方：
  python3 -I scripts/RepoStats.py            # docs/STATS.json を書き、README の STATS ブロックを更新
  python3 -I scripts/RepoStats.py --check    # 書き換えずに、ずれていれば終了コード 1
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BEGIN = "<!-- STATS:BEGIN（scripts/RepoStats.py が生成。手で書き換えない） -->"
END = "<!-- STATS:END -->"


def count_decls():
    modules = sorted((ROOT / "CFT").rglob("*.lean"))
    thm = 0
    for f in modules:
        for line in f.read_text(encoding="utf-8").splitlines():
            if re.match(r"(theorem|lemma)\s", line):
                thm += 1
    return len(modules), thm


def count_aliases():
    total = 0
    for f in (ROOT / "CFT").rglob("*.lean"):
        total += sum(1 for l in f.read_text(encoding="utf-8").splitlines() if l.startswith("alias "))
    return total


def count_audit_lines():
    f = ROOT / "Audit.lean"
    return sum(1 for l in f.read_text(encoding="utf-8").splitlines() if l.startswith("#print axioms"))


def axiom_distribution():
    f = ROOT / "audit.txt"
    if not f.exists():
        return None
    text = f.read_text(encoding="utf-8")
    # 折り返しをつなぐ：「depends on axioms: [」から「]」まで
    dist = {}
    for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", text):
        key = ", ".join(a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip())
        dist[key] = dist.get(key, 0) + 1
    none = len(re.findall(r"does not depend on any axioms", text))
    if none:
        dist["(なし)"] = none
    sorry = len(re.findall(r"sorryAx", text))
    return {"distribution": dist, "total": sum(dist.values()), "sorryAx": sorry}


def stats():
    modules, thm = count_decls()
    return {
        "modules": modules,
        "theorems": thm,
        "aliases": count_aliases(),
        "audit_lines": count_audit_lines(),
        "audit": axiom_distribution(),
    }


def render(s):
    lines = [
        BEGIN,
        "",
        "| 項目 | 数 |",
        "|---|---:|",
        f"| CFT 以下のモジュール | {s['modules']:,} |",
        f"| 公開 theorem / lemma | {s['theorems']:,} |",
        f"| 別名（alias） | {s['aliases']:,} |" if s["aliases"] is not None else "| Index の別名 | （未取得） |",
        f"| Audit.lean の #print axioms | {s['audit_lines']:,} |",
    ]
    a = s["audit"]
    if a:
        lines.append(f"| audit.txt の記録件数 | {a['total']:,} |")
        lines.append(f"| audit.txt の sorryAx | {a['sorryAx']} |")
        for k, v in sorted(a["distribution"].items(), key=lambda kv: -kv[1]):
            lines.append(f"| 公理 [{k}] | {v:,} |")
    lines += ["", END]
    return "\n".join(lines)


def main():
    check = "--check" in sys.argv
    s = stats()
    js = json.dumps(s, ensure_ascii=False, indent=2) + "\n"
    out = ROOT / "docs" / "STATS.json"
    readme = ROOT / "README.md"
    block = render(s)
    rtext = readme.read_text(encoding="utf-8")
    if BEGIN in rtext and END in rtext:
        new_readme = re.sub(re.escape(BEGIN) + r".*?" + re.escape(END), lambda m: block, rtext, flags=re.S)
    else:
        new_readme = None
    if check:
        ok = out.exists() and out.read_text(encoding="utf-8") == js
        ok = ok and (new_readme is None or new_readme == rtext)
        print("OK" if ok else "数がずれています：python3 -I scripts/RepoStats.py を実行してください")
        sys.exit(0 if ok else 1)
    out.write_text(js, encoding="utf-8")
    if new_readme is not None:
        readme.write_text(new_readme, encoding="utf-8")
    print(js)


if __name__ == "__main__":
    main()
