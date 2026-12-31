"""Materialize just the checked sources. Supply a pinned openai/math checkout."""
from pathlib import Path
import shutil, subprocess, sys
root = Path(__file__).resolve().parent
up = Path(sys.argv[1]).resolve()
rev = "0364b3e06d1c3b91010358658966a9ae79491f15"
assert subprocess.check_output(["git","-C",up,"rev-parse","HEAD"],text=True).strip()==rev
sys.argv[:] = [sys.argv[0],str(up/"lean")]
# Load the import walker without running the full catalogue report.
import closure
dest=root/"vendor"
def install(src,out):
    if not src.is_file():
        raise FileNotFoundError(src)
    out.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,out)
roots = sorted({mod for f in root.glob("*.lean")
                for mod in closure.module_imports(f) if mod.startswith("OAI.")})
seen=set()
for target in roots:
    mods, missing, outside = closure.walk(target)
    assert not missing and outside <= {"Lean","Mathlib","Std"}, (target,missing,outside)
    seen |= mods
for mod in sorted(seen):
    src=closure.file_name(mod)
    install(src,dest/src.relative_to(up/"lean"))
install(up/"LICENSE",dest/"LICENSE")
print(len(seen),"pinned modules materialized")
for folder in ("ThreeSquaresLib","OG10"):
    for file in (root.parent/folder).glob("*.lean"):
        install(file,dest/folder/file.name)
install(root.parent/"OG10.lean",dest/"OG10.lean")
install(root.parent/"ThreeSquaresLib/LICENSE",dest/"ThreeSquaresLib/LICENSE")
import hashlib
expected={}
for line in (root/"OAI-SHA256SUMS").read_text().splitlines():
    digest,rel=line.split("  ",1)
    expected[rel]=digest
actual={str(closure.file_name(m).relative_to(up/"lean")):hashlib.sha256(
    (dest/closure.file_name(m).relative_to(up/"lean")).read_bytes()).hexdigest() for m in seen}
if actual!=expected:
    raise SystemExit("Local import graph or source hash differs from the checked snapshot")
install(up/"lean"/closure.hc/"NOTICE",dest/"NOTICE")
print("OpenAI source hashes verified.")
from indexing import materialize
materialize(dest)
# Keep the Lean root layout identical to the validated standalone build.
for item in ("OAI","OG10","ThreeSquaresLib","OG10.lean"):
    link=root/item
    target=dest/item
    if not link.exists() and not link.is_symlink():
        link.symlink_to(Path("vendor")/item, target_is_directory=target.is_dir())
    if not link.is_symlink() or link.resolve()!=target.resolve():
        raise SystemExit("Unrelated file at "+str(link))
