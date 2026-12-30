"""Generate or check the explicit list of Lean dependency queries."""
import sys,re
from pathlib import Path
src = Path(__file__).parent
names = [n for p in sorted((src/"OG10").glob("*.lean")) for n in re.findall(
    r"^theorem\s+(\w+)", p.read_text(), re.M)]
if not names or len(names) != len(set(names)):
    raise SystemExit("Empty or ambiguous theorem inventory")
content = "import OG10\n\n#print axioms ThreeSquares.sum_three_sq_iff\n" + "".join(
    "#print axioms OG10."+name+"\n" for name in names)
if "--write" in sys.argv:
    (src/"Audit.lean").write_text(content)
if (src/"Audit.lean").read_text()!=content:
    raise SystemExit("Audit list out of date")
print(len(names),"local theorems")
if "--log" in sys.argv:
    log=Path(sys.argv[sys.argv.index("--log")+1]).read_text()
    for name in ["ThreeSquares.sum_three_sq_iff"]+["OG10."+n for n in names]:
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
        if not match:
            if "'"+name+"' does not depend on any axioms" in log: continue
            raise SystemExit("Missing result for "+name)
        if set(x.strip() for x in match.group(1).split(","))-{"propext","Classical.choice","Quot.sound"}:
            raise SystemExit("Unexpected axioms for "+name)
    print("Dependency audit passed")
