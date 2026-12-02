"""Summarize the output of `lake env lean Audit.lean`.

Usage: python3 scripts/audit_summary.py audit.txt

Lean wraps long axiom lists onto several lines; this script joins them first,
then counts each audited theorem once. It prints a short table, writes the same
table in Markdown to $GITHUB_STEP_SUMMARY when that variable is set, and exits
with status 1 if any theorem uses sorryAx or an axiom other than propext,
Classical.choice and Quot.sound, if Lean reported an error, or if nothing was
audited.
"""
import os
import re
import sys

STANDARD = {"propext", "Classical.choice", "Quot.sound"}

text = open(sys.argv[1], encoding="utf-8").read()

# Join continuation lines: every audit entry starts with a quote.
entries, errors = [], []
for line in text.splitlines():
    if re.search(r"\berror\b", line) and not line.startswith("'"):
        errors.append(line)
    elif line.startswith("'") or not entries:
        entries.append(line)
    else:
        entries[-1] += " " + line.strip()

none, std, other = 0, 0, []
for e in entries:
    if "does not depend on any axioms" in e:
        none += 1
        continue
    m = re.search(r"depends on axioms: \[(.*)\]", e)
    if not m:
        continue
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    if axioms <= STANDARD:
        std += 1
    else:
        other.append(e)

sorry = [e for e in other if "sorryAx" in e]
total = none + std + len(other)

rows = [
    ("Audited declarations", total),
    ("Standard axioms only (propext, Classical.choice, Quot.sound)", std),
    ("No axioms at all", none),
    ("Using sorryAx", len(sorry)),
    ("Using any other axiom", len(other) - len(sorry)),
    ("Lean errors", len(errors)),
]

width = max(len(r[0]) for r in rows)
print("Axiom audit")
for name, n in rows:
    print(f"  {name.ljust(width)}  {n:>6}")
for e in other[:50]:
    print("  NOT STANDARD: " + e)
for e in errors[:50]:
    print("  ERROR: " + e)

summary = os.environ.get("GITHUB_STEP_SUMMARY")
if summary:
    with open(summary, "a", encoding="utf-8") as f:
        f.write("## Axiom audit\n\n| | |\n|---|---:|\n")
        for name, n in rows:
            f.write(f"| {name} | {n} |\n")
        if other or errors:
            f.write("\n```\n" + "\n".join(other[:50] + errors[:50]) + "\n```\n")

ok = total > 0 and not other and not errors
sys.exit(0 if ok else 1)
