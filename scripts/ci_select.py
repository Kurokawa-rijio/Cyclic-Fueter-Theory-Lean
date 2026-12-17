"""Decide how much the CI checks for one push, and prepare the audit input.

mode = full     : build everything and audit every line of Audit.lean
                  (commit message contains "[full]", pull request,
                  manual run, unknown previous commit, or lakefile / toolchain / manifest changed)
mode = partial  : build only the changed modules (and what they import) and audit
                  only the theorems declared in them
mode = none     : no Lean module changed, or a push to main (main only receives
                  fast-forwards of commits already checked in full); skip build and audit

Writes /tmp/ci_targets (module names), /tmp/audit_header.lean, /tmp/audit_body.txt,
and prints "mode=<mode>" for $GITHUB_OUTPUT.
Environment: BEFORE, SHA, EVENT, REF, MSG.
"""
import os
import re
import subprocess

before = os.environ.get("BEFORE", "")
sha = os.environ.get("SHA", "HEAD")
event = os.environ.get("EVENT", "")
ref = os.environ.get("REF", "")
msg = os.environ.get("MSG", "")

AUDIT = "Audit.lean"
audit_lines = open(AUDIT, encoding="utf-8").read().split("\n")
first = next(i for i, l in enumerate(audit_lines) if l.startswith("#print axioms"))
body_all = [l for l in audit_lines[first:] if l.startswith("#print axioms")]


def write_full():
    open("/tmp/audit_header.lean", "w", encoding="utf-8").write("\n".join(audit_lines[:first]) + "\n")
    open("/tmp/audit_body.txt", "w", encoding="utf-8").write("\n".join(body_all) + "\n")
    open("/tmp/ci_targets", "w").write("")
    print("mode=full")


def changed_files():
    if not before or set(before) == {"0"}:
        return None
    r = subprocess.run(["git", "diff", "--name-only", "--diff-filter=AMR", before, sha],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None
    return [f for f in r.stdout.split("\n") if f]


def declared(path):
    names, stack = [], []
    for line in open(path, encoding="utf-8"):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1))
            continue
        m = re.match(r"^end\s+(\S+)", line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = re.match(r"^(?:protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+(\S+)", line)
        if m:
            n = m.group(1)
            if n.startswith("_root_."):
                names.append(n[len("_root_."):])
            else:
                names.append(".".join(stack + [n]) if stack else n)
    return names


full_reasons = "[full]" in msg or event in ("pull_request", "workflow_dispatch")
files = None if full_reasons else changed_files()
settings = ("lakefile.lean", "lean-toolchain", "lake-manifest.json")
if ref == "refs/heads/main" and event == "push" and "[full]" not in msg:
    # main only receives fast-forwards of commits already checked in full on the work branch
    open("/tmp/ci_targets", "w").write("")
    print("mode=none")
elif files is None or any(f in settings for f in files):
    write_full()
else:
    mods = [f for f in files if f.startswith("CFT/") and f.endswith(".lean")
            and f != "CFT/Index.lean" and os.path.exists(f)]
    if not mods:
        open("/tmp/ci_targets", "w").write("")
        print("mode=none")
    else:
        targets = [m[:-len(".lean")].replace("/", ".") for m in mods]
        want = set()
        for m in mods:
            want.update(declared(m))
        body = [l for l in body_all if l[len("#print axioms "):].strip() in want]
        header = ["import " + t for t in targets]
        open("/tmp/ci_targets", "w").write(" ".join(targets) + "\n")
        open("/tmp/audit_header.lean", "w", encoding="utf-8").write("\n".join(header) + "\n")
        open("/tmp/audit_body.txt", "w", encoding="utf-8").write("\n".join(body) + ("\n" if body else ""))
        print("mode=partial")
