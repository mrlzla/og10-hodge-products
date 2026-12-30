"""Verify presence and dependencies of every new proof, never parse a failed Lean run."""
from pathlib import Path
import re, subprocess

here = Path(__file__).resolve().parent
proofs = set()
for file in ("OG10Bridge.lean","Witt.lean","Actions.lean"):
    prefix = "OG10.Witt." if file == "Witt.lean" else "OG10Bridge."
    for name in re.findall(r"^theorem\s+(\w+)",(here/file).read_text(),re.M):
        proofs.add(prefix+name)
queries=set(re.findall(r"^#print axioms\s+(\S+)",(here/"Verify.lean").read_text(),re.M))
if not proofs <= queries:
    raise SystemExit("Missing queries: "+str(proofs-queries))
r=subprocess.run(["lake","env","lean","Verify.lean"],cwd=here,text=True,capture_output=True)
if r.returncode:
    raise SystemExit(r.stdout+r.stderr)
for decl in sorted(queries):
    m=re.search("'"+re.escape(decl)+r"' depends on axioms:\s*\[([^\]]*)\]",r.stdout)
    if not m:
        if "'"+decl+"' does not depend on any axioms" in r.stdout:
            continue
        raise SystemExit("No usable result: "+decl)
    deps={a.strip() for a in m.group(1).split(",")}
    if not deps <= {"Classical.choice","propext","Quot.sound"}:
        raise SystemExit("Unexpected dependency: "+str(deps))
print(r.stdout.strip())
print(f"Verified {len(proofs)} local and {len(queries-proofs)} imported declarations.")
