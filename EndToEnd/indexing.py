"""Reproducible Lean 4.34.1 workaround for leanprover/lean4#16928.

Only change the generated copy, after checking the upstream digest. The
additional command runs after the last declaration, before .olean export.
"""
from pathlib import Path
import hashlib

path = Path("OAI/AlgebraicGeometry/DivisorClass/Chern/Holomorphic/EnergyContinuousExt.lean")
original = "b3b0f99e2d3160180c197063910849accf4323d8ae1d0f2f8a98885fbaa1cda4"
generated = "a81a71b37ec431c241a6f50e8e94706c465f4c40b780878a10ac8837a7dd1fb3"
extra = b'\nrun_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "EnergyContinuousExt"\n'

def materialize(vendor):
    target = vendor / path
    if not target.resolve().is_relative_to(vendor.resolve()):
        raise ValueError(f"Outside the vendor directory: {target}")
    src = target.read_bytes()
    if hashlib.sha256(src).hexdigest() != original:
        raise ValueError(f"Expected the pinned upstream source at {target}")
    if hashlib.sha256(src + extra).hexdigest() != generated:
        raise ValueError("Unexpected generated digest")
    target.write_bytes(src + extra)
    print("Omitting EnergyContinuousExt from automatic premise suggestions on Lean 4.34.1.")

def check_materialized(root):
    """Check all manifest paths, permitting exactly the documented suffix."""
    checked = 0
    for line in (root / "OAI-SHA256SUMS").read_text().splitlines():
        digest, rel = line.split("  ", 1)
        data = (root / "vendor" / rel).read_bytes()
        if Path(rel) == path:
            if hashlib.sha256(data).hexdigest() != generated or not data.endswith(extra):
                raise ValueError(f"Unrecognized suggestion-index adjustment to {rel}")
            data = data[:-len(extra)]
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Source mismatch: {rel}")
        checked += 1
    return checked

if __name__ == "__main__":
    materialize(Path(__file__).resolve().parent / "vendor")
