#!/usr/bin/env python3
"""Generate FILE_GUIDE.md from the current module tree.

The guide lists every module under CFT/ with the first line of its
header comment (the module's own statement of what it proves) and its
theorem/lemma count. Modules without a header comment are listed as
such, so missing module documentation is visible rather than hidden.
The historical v0.6.0 -> v1.6.1 renaming table is kept verbatim as an
appendix; it is read from the existing FILE_GUIDE.md between the
appendix markers, or seeded from the pre-existing table on first run.

Run from the repository root:
  python3 scripts/GenerateFileGuide.py           # rewrite FILE_GUIDE.md
  python3 scripts/GenerateFileGuide.py --check   # exit 1 if out of date
Python 3, standard library only.
"""
import collections
import glob
import os
import re
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BEGIN = "<!-- BEGIN historical renaming table -->"
END = "<!-- END historical renaming table -->"


def header_line(text):
    """First meaningful line of the first block comment, or None."""
    m = re.search(r"/-!?(.*?)-/", text, re.S)
    if not m:
        return None
    for line in m.group(1).splitlines():
        line = line.strip().lstrip("#").strip()
        if line:
            return line
    return None


def decl_count(text):
    return len(re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?"
                          r"(?:theorem|lemma)\s", text, re.M))


def historical_table():
    path = os.path.join(root, "FILE_GUIDE.md")
    if not os.path.exists(path):
        return ""
    old = open(path, encoding="utf-8").read()
    if BEGIN in old and END in old:
        return old.split(BEGIN, 1)[1].split(END, 1)[0].strip("\n")
    # First run: keep the whole pre-existing guide as the appendix.
    return old.strip("\n")


def render():
    files = sorted(glob.glob(os.path.join(root, "CFT", "**", "*.lean"),
                             recursive=True))
    rows = []
    missing = 0
    for path in files:
        rel = os.path.relpath(path, root)
        text = open(path, encoding="utf-8", errors="replace").read()
        head = header_line(text)
        if head is None:
            missing += 1
            head = "（冒頭説明なし）"
        head = head.replace("|", "‖")
        if len(head) > 120:
            head = head[:119] + "…"
        rows.append((rel, head, decl_count(text)))
    by_folder = collections.OrderedDict()
    for rel, head, n in rows:
        parts = rel.split(os.sep)
        folder = parts[1] if len(parts) > 2 else "CFT（直下）"
        by_folder.setdefault(folder, []).append((rel, head, n))

    out = []
    out.append("# FILE GUIDE — 現在のモジュール一覧")
    out.append("")
    out.append("この一覧は `scripts/GenerateFileGuide.py` が現在のモジュール構成から"
               "生成する。各行の説明はそのモジュール冒頭のコメントの第1行であり、"
               "モジュール自身の主張の要約である。冒頭説明のないモジュールは"
               "その旨を明記する。定理数は `theorem` / `lemma` 宣言の字面の数であり、"
               "種類分類（定義・計算・部品・主張）ではない。")
    out.append("")
    out.append(f"モジュール総数: {len(rows)}（冒頭説明なし: {missing}）")
    out.append("")
    for folder, items in by_folder.items():
        out.append(f"## {folder}（{len(items)} モジュール）")
        out.append("")
        out.append("| パス | 冒頭説明（第1行） | 定理・補題数 |")
        out.append("|---|---|---:|")
        for rel, head, n in items:
            out.append(f"| `{rel}` | {head} | {n} |")
        out.append("")
    out.append("## 付録：歴史記録（v0.6.0 → v1.6.1 ファイル名対応表）")
    out.append("")
    out.append(BEGIN)
    out.append(historical_table())
    out.append(END)
    out.append("")
    return "\n".join(out), len(rows), missing


def main():
    content, total, missing = render()
    path = os.path.join(root, "FILE_GUIDE.md")
    if "--check" in sys.argv:
        current = open(path, encoding="utf-8").read() if os.path.exists(path) else ""
        if current != content:
            print("FILE_GUIDE.md is out of date; run scripts/GenerateFileGuide.py")
            return 1
        print(f"FILE_GUIDE.md up to date: {total} modules, {missing} without header")
        return 0
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(content)
    print(f"wrote FILE_GUIDE.md: {total} modules, {missing} without header")
    return 0


if __name__ == "__main__":
    sys.exit(main())
