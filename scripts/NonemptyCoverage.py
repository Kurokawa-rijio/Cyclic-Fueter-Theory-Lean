"""X.6：台帳の「完」の行の定理名の欄にある定理と、仮定をみたす例の証明の対応表を作る。
使い方：リポジトリの一番上で  python3 scripts/NonemptyCoverage.py"""
import collections
import glob
import re

HEAD = r"^\| [IVX]+\."
STATE = r"^(完|部|数値|未着手|🔒)"
audit = [l.split()[2] for l in open("Audit.lean", encoding="utf-8") if l.startswith("#print axioms")]
full, by = set(audit), collections.defaultdict(list)
for a in audit:
    p = a.split(".")
    for i in range(len(p)):
        by[".".join(p[i:])].append(a)

ex = collections.defaultdict(list)
for f in sorted(glob.glob("CFT/**/*.lean", recursive=True)):
    if f.endswith(("HypothesisType.lean", "HypothesisTypeBranch.lean")):
        continue
    ns = ""
    text = open(f, encoding="utf-8").read()
    for m in re.finditer(r"^namespace (\S+)|^theorem (\S+)[^\n]*?:\s*\n?\s*(hyp%|hypExcept%|hypExceptIn%) (\S+)([ \d]*)", text, re.M):
        if m[1]:
            ns = m[1]
            continue
        parts, t = ns.split("."), None
        for i in range(len(parts), -1, -1):
            c = ".".join(parts[:i] + [m[4]])
            if c in full:
                t = c
                break
        if t:
            ex[t].append((f"{ns}.{m[2]}", m[3], m[5].strip()))

rows, bad, extra, amb, unk = [], [], {}, {}, {}
for l in open("docs/CLAIM_STATUS_JA.md", encoding="utf-8"):
    if not re.match(HEAD, l):
        continue
    r = [c.strip() for c in l.strip().strip("|").split(" | ")]
    k = next((i for i, c in enumerate(r) if i >= 2 and re.match(STATE, c)), None)
    if k is None or not r[k].startswith("完"):
        continue
    names = []
    for t in dict.fromkeys(re.findall(r"`([^`\s]+)`", r[k + 1])):
        names += [t] if t in full else by.get(t, [])
        if t not in full and len(by.get(t, [])) > 1:
            amb[(r[0], t)] = by[t]
        if t not in full and not by.get(t):
            unk[(r[0], t)] = "欄"
    names = [t for t in dict.fromkeys(names) if ".Nonempty" not in t]
    miss = [t for t in names if t not in ex]
    bad += [(r[0], t) for t in miss]
    rows.append((r[0], names, miss))
    for t in re.findall(r"[A-Za-z_][\w.'′₀-₉]*[\w'′]", l):
        if "_" in t or "." in t:
            c = t if t in full else (by[t][0] if len(by.get(t, [])) == 1 else None)
            if not c and len(by.get(t, [])) > 1 and not set(by[t]) & set(names):
                amb[(r[0], t)] = by[t]
            if c and c not in names and not re.search(r"\.Nonempty(?!YamabeNeck)|_nonempty$|_inconsistent$", c):
                extra.setdefault(c, []).append(r[0])

allt = {t for _, ns, _ in rows for t in ns}
part = sorted(t for t in allt if t in ex and all(k != "hyp%" for _, k, _ in ex[t]))
out = ["# X.6：仮定をみたす例の対応表", "",
       "`scripts/NonemptyCoverage.py` で作る。範囲は、台帳の「完」の行の**定理名の欄**にある定理。", "",
       f"- 項目 {len(rows)}、定理 {len(allt)}、例の証明があるもの {len(allt) - len({t for _, t in bad})}、ないもの {len({t for _, t in bad})}",
       "- 例は、定理の型の表に出た仮定（∧ の枝ごと、宇宙 0。↔・∃・¬・≠・∀ᶠ の内側と定義の中は開かない）をみたす値。定数や 0 のこともある", "",
       "## 仮定を一つだけ外した残りについて示したもの", "",
       "「存在しない」ことを述べる定理と、背理法の途中の補題。全部の仮定をみたす値はない（そのことが定理の内容）。", "",
       "| 定理 | 外した仮定（番号） | 例 |", "|---|---|---|"]
for t in part:
    for n, k, a in ex[t]:
        memo = "。枝 (3) では Ω ≠ 0 が外れるので、次の行を使う" if t.endswith("xiv8_superposition_headline") and k == "hypExcept%" else ""
        out.append(f"| `{t}` | {a}（{k}）{memo} | `{n}` |")
out += ["", "## 項目ごと", "", "| 項目 | 定理 → 例 |", "|---|---|"]
for i, ns, miss in rows:
    out.append(f"| {i} | " + "<br>".join(f"`{t}` → " + (f"`{ex[t][0][0]}`" if t in ex else "**なし**") for t in ns) + " |")
done_items = {re.sub(r"[ (].*", "", i).replace("′", "p").replace(".", "_").replace("-", "_") for i, _, _ in rows}
for m in re.finditer(r"^alias (\S+) := (\S+)", open("CFT/Index.lean", encoding="utf-8").read(), re.M):
    it = next((d for d in sorted(done_items, key=len, reverse=True) if m[1].startswith(d + "_")), None)
    if it and m[2] in full:
        extra.setdefault(m[2], []).append(it.replace("_", ".", 1) + "（索引）")
extra = {t: v for t, v in extra.items() if t not in allt}
no = sorted(t for t in extra if t not in ex)
part2 = sorted(t for t in extra if t in ex and all(k != "hyp%" for _, k, _ in ex[t]))
out += ["", "## 本文か索引（`CFT/Index.lean`）にだけ名前が出る定理", "",
        f"{len(extra)} 本のうち、例の証明があるもの {len(extra) - len(no)}。ないものは、差し替えた旧い定理、仮定が両立しないか首にあてはまらない旧い部品、別の定理に置き換わった旧い組立て（XV.26 の周期解の枝は、例があるかを調べていない。II.5 の `c2_not_nonneg` は、実の点をもつ C2 枠があるか不明）：", ""]
out += [f"- `{t}`（{'、'.join(sorted(set(extra[t])))}）" for t in no]
out += ["", "仮定を一つだけ外した残りについて示したもの：", ""]
out += [f"- `{t}`：{ex[t][0][2]} 番を外した。例 `{ex[t][0][0]}`" for t in part2]
out += ["", "| 定理 | 項目 | 例 |", "|---|---|---|"]
out += [f"| `{t}` | {'、'.join(sorted(set(extra[t])))} | `{ex[t][0][0]}` |" for t in sorted(extra) if t in ex]
for (i, t), v in amb.items():
    print("ambiguous", i, t, v)
for i, t in unk:
    print("unresolved", i, t)
print("text only", len(extra), "without example", len(no), *no, sep="\n  ")
open("docs/NONEMPTY_COVERAGE_JA.md", "w", encoding="utf-8").write("\n".join(out) + "\n")
print("items", len(rows), "theorems", len(allt), "missing", len(bad))
for b in bad:
    print(*b)
