#!/usr/bin/env python3
"""docs/PROOF_INDEX_JA.md を作る：台帳の項目を章の順に並べ、判定・見出しの始まり・定理の名前と、その定理があるファイルを書く。

使い方（リポジトリの一番上で）：python3 scripts/GenerateProofIndex.py
定理の場所は CFT/ の宣言（theorem・lemma・alias）から探す。台帳の本文は docs/CLAIM_STATUS_JA.md が正本。
"""
import collections, glob, os, re

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
where = collections.defaultdict(list)
for f in sorted(glob.glob("CFT/**/*.lean", recursive=True)):
    if f == "CFT/Index.lean":
        continue
    st = []
    for l in open(f, encoding="utf-8"):
        m = re.match(r"(namespace|section|end)\b\s*([\w.']*)", l)
        if m:
            if m[1] == "end":
                if st: st.pop()
            else:
                st.append(m[2] if m[1] == "namespace" else "")
            continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:nonrec |protected )?(?:theorem|lemma|alias)\s+([\w.'₀-₉]+)", l)
        if m:
            full = ".".join([s for s in st if s] + [m[1]])
            p = full.split(".")
            for i in range(len(p)):
                where[".".join(p[i:])].append((full, f))

ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII", "XIII", "XIV", "XV"]
NAMES = {"I": "四元数と量子球", "II": "3 次元の枠と空間の相", "III": "接合", "IV": "時間発展とミニ超空間", "V": "Dirac 場と量子応力", "VI": "量子化と半古典極限", "VII": "内部空間とゼロモード", "VIII": "弦の側との比較", "IX": "場の方程式・熱力学・JT", "X": "保存則・摂動・形の揺らぎ", "XI": "安定性と弱い重力予想", "XII": "極分解と自己双対接続", "XIII": "帽子と首の共形の形", "XIV": "静的な解", "XV": "全体の理論"}
rows = []
for l in open("docs/CLAIM_STATUS_JA.md", encoding="utf-8"):
    m = re.match(r"^\| ([IVX]+)\.([^ (|]+)", l)
    if not m:
        continue
    r = [c.strip() for c in re.split(r"(?<!\\)\|", l.strip().strip("|"))]
    k = next((i for i, c in enumerate(r) if i >= 2 and re.match(r"^(完|部|数値|未着手|🔒)", c)), None)
    if k is None:
        continue
    num = re.match(r"\d+", m[2])
    rows.append((ROMAN.index(m[1]), int(num[0]) if num else 99, m[2], f"{m[1]}.{m[2]}", r[1], re.split(r"[（(、]旧", r[k])[0].strip(), r[k + 1]))
rows.sort(key=lambda t: (t[0], t[1], t[2]))
out = ["# 証明の索引（台帳の項目 → 定理 → ファイル）", "", "`scripts/GenerateProofIndex.py` が生成する。手で書き換えない。見出しの全文・限定は `docs/CLAIM_STATUS_JA.md`、モジュールの一覧は `FILE_GUIDE.md`。", ""]
cnt = collections.Counter(re.match(r"完|部|数値|未着手|🔒", t[5])[0] for t in rows)
out += [f"項目 {len(rows)}：" + "、".join(f"{a} {b}" for a, b in cnt.most_common()), ""]
miss = 0
for c, name in enumerate(ROMAN):
    part = [t for t in rows if t[0] == c]
    if not part:
        continue
    out += [f"## {name}　{NAMES[name]}（{len(part)} 件）", ""]
    for _, _, _, lab, title, st, names in part:
        t = re.split(r"[。:：]", title)[0]
        out.append(f"- **{lab}**（{st}）{t[:90]}")
        ns, by = "", collections.OrderedDict()
        for n in re.findall(r"`([^`]+)`", names):
            c0 = [n] + ([ns + "." + n] if ns and not n.startswith("CFT.") else [])
            if n.startswith("CFT.") and "." in n[4:]:
                ns = n.rsplit(".", 1)[0]
            hit = next((where[x] for x in reversed(c0) if x in where), None)
            if hit:
                by.setdefault(hit[0][1] if len({h[1] for h in hit}) == 1 else "同じ名前が複数", []).append(n.split(".")[-1])
            elif re.fullmatch(r"[\w.']+", n):
                miss += 1
                by.setdefault("定義・名前空間など（定理ではない）", []).append(n)
        for f, v in by.items():
            out.append(f"  - {'`' + f + '`' if f.startswith('CFT') else f}：" + "、".join(f"`{x}`" for x in v))
    out.append("")
open("docs/PROOF_INDEX_JA.md", "w", encoding="utf-8").write("\n".join(out))
print(len(rows), dict(cnt), "missing", miss)
