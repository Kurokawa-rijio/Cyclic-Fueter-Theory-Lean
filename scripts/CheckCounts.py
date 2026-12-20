#!/usr/bin/env python3
"""Check that every count stated for the current snapshot matches the tree.

This is the single source for the snapshot numbers: the counts are computed
from the Lean sources, `Audit.lean`, `audit.txt` and the claim ledger
(`docs/CLAIM_STATUS_JA.md`), and the numbers written in `README.md`,
`audit.txt` and the ledger's summary line are checked against them.
Historical counts (released versions, dated stage records) are not checked;
only the phrases that describe the current snapshot are.

Run from the repository root:  python3 scripts/CheckCounts.py
Exit status 0 means every checked number agrees; 1 lists the mismatches.
Python 3, standard library only; nothing is modified.
"""
import collections
import glob
import os
import re
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read(path):
    with open(os.path.join(root, path), encoding="utf-8") as fh:
        return fh.read()


# --- counts computed from the tree -------------------------------------------
mods = sorted(
    os.path.relpath(f, os.path.join(root, "CFT"))[:-5]
    for f in glob.glob(os.path.join(root, "CFT/**/*.lean"), recursive=True)
)
theorems = aliases = index_aliases = priv_theorems = priv_lemmas = 0
# Audit groups: folder under CFT/, with all aliases as their own group and
# the root module SphericalTheory counted with Quantum (the grouping the
# recorded split audit used).
groups = collections.Counter()
for m in mods:
    top = m.split("/")[0] if "/" in m else "Quantum"
    for ln in read(f"CFT/{m}.lean").splitlines():
        t = re.match(r"^(theorem|lemma|alias)\s", ln)
        if t:
            if t.group(1) == "alias":
                aliases += 1
                if m == "Index":
                    index_aliases += 1
                groups["index aliases"] += 1
            else:
                theorems += 1
                groups[top] += 1
        elif re.match(r"^private theorem\s", ln):
            priv_theorems += 1
        elif re.match(r"^private lemma\s", ln):
            priv_lemmas += 1
entries = theorems + aliases

audit_names = re.findall(r"^#print axioms (\S+)$", read("Audit.lean"), re.M)
umbrella = re.findall(r"^import CFT\.(\S+)$", read("CFT.lean"), re.M)

audit_txt = read("audit.txt")
txt_names = []
dist = collections.Counter()
# Entries may wrap: the axiom list can continue on following lines.
for m in re.finditer(
    # Greedy name: declaration names may themselves end in a prime (').
    r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    audit_txt, re.M,
):
    txt_names.append(m.group(1))
    axioms = re.sub(r"\s+", " ", m.group(2) or "").strip()
    dist[axioms] += 1
dist_order = [
    "propext, Classical.choice, Quot.sound",
    "propext, Quot.sound",
    "propext",
    "",
]
distribution = [dist[k] for k in dist_order]

# Claim ledger: count the judgement column of the 10-column item tables.
ledger = read("docs/CLAIM_STATUS_JA.md")
judgements = collections.Counter()
for ln in ledger.splitlines():
    parts = ln.split("|")
    if len(parts) != 12 or parts[1].strip() in ("項目", "---"):
        continue
    j = re.sub(r"（旧[:：].*）$", "", parts[7].strip())
    j = re.sub(r"、旧[:：].*）$", "）", j)
    judgements[j] += 1
ledger_order = ["完（単一）", "完（連言）", "部品完", "部（推論欠落）",
                "部（主張が強い）", "数値", "未着手"]
ledger_counts = [judgements[k] for k in ledger_order]

computed = {
    "modules": len(mods),
    "theorems": theorems,
    "aliases": aliases,
    "index_aliases": index_aliases,
    "other_aliases": aliases - index_aliases,
    "private": priv_theorems + priv_lemmas,
    "private_theorems": priv_theorems,
    "private_lemmas": priv_lemmas,
    "entries": entries,
    "distribution": distribution,
    "groups": dict(groups),
    "ledger": ledger_counts,
    "ledger_total": sum(ledger_counts),
}

# --- checks -------------------------------------------------------------------
problems = []


def check(label, ok, detail=""):
    print(f"{'ok  ' if ok else 'FAIL'} {label}" + (f"  {detail}" if detail else ""))
    if not ok:
        problems.append(label)


def num(n):
    return f"{n:,}"


check("audit entries = theorems + aliases", len(audit_names) == entries,
      f"Audit.lean {len(audit_names)}, computed {entries}")
check("audit names unique", len(set(audit_names)) == len(audit_names))
check("CFT.lean imports every module", len(umbrella) == len(mods),
      f"{len(umbrella)} imports, {len(mods)} modules")
check("audit.txt names match Audit.lean in order", txt_names == audit_names,
      f"audit.txt {len(txt_names)} entries")
check("audit.txt: no sorryAx", "sorryAx" not in audit_txt)
check("audit.txt: only standard axiom sets",
      set(dist) <= set(dist_order), f"sets {sorted(dist)}")
check("ledger judgements all in the seven kinds",
      set(judgements) <= set(ledger_order), f"kinds {sorted(judgements)}")

readme = read("README.md")
readme_phrases = [
    f"{computed['modules']} Lean modules",
    f"{num(theorems)} public `theorem` declarations",
    f"{aliases} aliases in total ({index_aliases} in the index module",
    f"{num(theorems)} + {aliases} = {num(entries)}",
    f"contains {num(entries)} `#print axioms` lines",
    f"private declarations ({computed['private']} of them: "
    f"{priv_theorems} private theorems and {priv_lemmas} private lemmas",
    f"all {num(entries)} entries depend only on Lean's standard axioms "
    f"({num(distribution[0])} on [propext, Classical.choice, Quot.sound], "
    f"{distribution[1]} on [propext, Quot.sound], "
    f"{distribution[2]} on [propext], {distribution[3]} on no axioms)",
    f"{computed['modules']} modules, every chunk exit 0",
    f"{num(entries)} entries, distribution as in the Overview",
]
for phrase in readme_phrases:
    check(f"README states: {phrase[:60]}...", phrase in readme)

group_phrase = ", ".join(
    f"{name} {num(groups[name])}"
    for name in ["Cartan", "Foundations", "Geometry", "Junction"]
) + f", Quantum {num(groups['Quantum'])} (run in 8 module-contiguous chunks), " \
    + ", ".join(
        f"{name} {num(groups[name])}"
        for name in ["Spherical", "Unification", "index aliases"]
    )
check("README audit group sizes", group_phrase in readme, group_phrase)

header = "\n".join(audit_txt.splitlines()[:10])
for phrase in [
    f"({computed['modules']} modules,",
    f"{num(theorems)} public theorems + {aliases} aliases = {num(entries)} entries)",
    f"All {num(entries)} entries",
    f"{num(distribution[0])} [propext, Classical.choice, Quot.sound], "
    f"{distribution[1]} [propext, Quot.sound],",
    f"{distribution[2]} [propext], {distribution[3]} on no axioms",
]:
    check(f"audit.txt header states: {phrase[:60]}...", phrase in header)

summary = " / ".join(
    f"{k}{v}" for k, v in zip(ledger_order, ledger_counts)
) + f" = {computed['ledger_total']}"
check("ledger summary line", summary in ledger, summary)

print()
for k, v in computed.items():
    print(f"{k}: {v}")
if problems:
    print(f"\n{len(problems)} mismatch(es): update the documents (or rerun "
          "scripts/GenerateAuditIndex.py / the audit) so they agree with "
          "the counts above.")
    sys.exit(1)
print("\nAll checked counts agree with the tree.")
