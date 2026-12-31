"""Verify presence and dependencies of every new proof, never parse a failed Lean run."""
from pathlib import Path
import re, subprocess
from indexing import check_materialized

here = Path(__file__).resolve().parent
print(f"Verified {check_materialized(here)} pinned sources with the documented index adjustment.")
proofs = set()
files = (
    "OG10Bridge.lean",
    "Witt.lean",
    "Actions.lean",
    "Transcendental.lean",
    "OrthogonalInvariants.lean",
    "Orientation.lean",
    "RationalFilter.lean",
    "Lefschetz.lean",
    "KernelBetti.lean",
    "Gysin.lean",
    "TraceChange.lean",
    "Geometric.lean",
    "Composition.lean",
    "TheoremOne.lean",
    "ResolvedGraph.lean",
    "CycleOrthogonality.lean",
    "SegreKernel.lean",
    "PeriodDetection.lean",
    "ProjectedPeriod.lean",
    "SurfacePeriods.lean",
    "SeedConstruction.lean",
    "Specialization.lean",
    "RootSplitting.lean",
    "CompositePeriod.lean",
    "SurfaceCriterion.lean",
    "OrbitThree.lean",
    "OrbitAlgebra.lean",
    "OrbitDivisor.lean",
    "MukaiSupport.lean",
    "OrbitMukai.lean",
    "SurfaceGysin.lean",
    "SurfaceAction.lean",
    "OrbitTrace.lean",
    "OrbitMultiplier.lean",
    "OrbitScaling.lean",
    "OrbitIsometry.lean",
    "NonzeroTest.lean",
    "OrbitTransport.lean",
    "MovingThree.lean",
    "PeriodQuadric.lean",
    "ChartTransfer.lean",
    "MukaiBoundary.lean",
    "PencilSections.lean",
    "OrbitEvaluation.lean",
    "OrbitCentral.lean",
    "OrbitSpread.lean",
    "OrbitPicard.lean",
    "RelativeSheets.lean",
    "OrbitBaseChange.lean",
    "PicardEnds.lean",
    "OrbitIdeal.lean",
    "OrbitSeparation.lean",
    "OrbitFibers.lean",
    "OrbitOverlap.lean",
    "OrbitDevissage.lean",
    "OrbitKTheory.lean",
    "OrbitChern.lean",
    "QuasiUniversal.lean",
    "QuasiFiltration.lean",
    "PicardComparison.lean",
    "GraphPrime.lean",
    "MukaiCharacter.lean",
    "MukaiAction.lean",
    "MukaiSheaf.lean",
    "OrbitLeading.lean",
    "PicardIncrements.lean",
    "OrbitSixSteps.lean",
    "FamilyCentral.lean",
    "OverlapDescent.lean",
    "GluedOrbit.lean",
    "OrbitTwo.lean",
    "OrbitFive.lean",
    "UnconditionalBounds.lean",
)
for file in files:
    prefix = "OG10.Witt." if file == "Witt.lean" else "OG10Bridge."
    for name in re.findall(r"^(?:public )?theorem\s+(\w+)", (here / file).read_text(), re.M):
        proofs.add(prefix + name)
queries = set(re.findall(r"^#print axioms\s+(\S+)", (here / "Verify.lean").read_text(), re.M))
if not proofs <= queries:
    raise SystemExit("Missing queries: " + str(proofs - queries))
r = subprocess.run(["lake", "env", "lean", "Verify.lean"], cwd=here, text=True, capture_output=True)
if r.returncode:
    raise SystemExit(r.stdout + r.stderr)
for decl in sorted(queries):
    m = re.search("'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", r.stdout)
    if not m:
        if "'" + decl + "' does not depend on any axioms" in r.stdout:
            continue
        raise SystemExit("No usable result: " + decl)
    deps = {a.strip() for a in m.group(1).split(",")}
    if not deps <= {"Classical.choice", "propext", "Quot.sound"}:
        raise SystemExit("Unexpected dependency: " + str(deps))
print(r.stdout.strip())
print(f"Verified {len(proofs)} local and {len(queries - proofs)} imported declarations.")
