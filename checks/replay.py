"""Run with python3 -B checks/replay.py. Python 3.10+ and standard library."""
from pathlib import Path
import subprocess
import sys
base = Path(__file__).resolve().parent
def run(path):
    return subprocess.check_output([sys.executable, "-B", path], cwd=base)
if not __debug__:
    raise SystemExit("Assertions must be enabled")
for path in ("check.py","arithmetic.py","orders-2-5/check.py",
             "orders-2-5/audit/independent.py","products/check.py",
             "bounds_and_involutions.py"):
    actual=run(path)
    expected=(base/Path(path).with_suffix(".txt")).read_bytes()
    if actual!=expected:
        raise SystemExit("Transcript mismatch in "+path)
    print(path, "passed")
