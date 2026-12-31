"""Static audit of selected Lean import closures in a pinned openai/math checkout.
Run with argument /path/to/math/lean. Only local module edges are counted.
"""
import collections, json, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
hc = "ComparatorChallenges/HodgeConjectureCMAbelianVarieties/"
ag = "OAI.AlgebraicGeometry."
ref = ag+"ComplexMultiplication.Reference."
targets = [
    "HodgeConjecture.Statement",
    "OAI.LinearAlgebra.CliffordAlgebra.KugaSatake",
    ref+"CycleClassMap",
    ag+"DivisorClass.Chern.Lefschetz",
    ag+"HodgeConjecture.DegreeTwo.Chern",
    ag+"HodgeConjecture.DegreeTwo.Algebraicity",
    ref+"EvenHodgeClasses",
    ag+"HilbertScheme.Presentations.ArbitraryClassification",
    ag+"Divisors.LineBundles.Graph.ChowNaturality",
    ag+"IntersectionTheory.ProjectionFormula.Chow",
    ref+"IntrinsicCycleSpan",
    ref+"ComponentComparison",
    ag+"CycleClass.Thom.Exterior",
    ag+"CycleClass.Thom.Intersection.Core",
    ag+"IntersectionTheory.ProjectionFormula.ChowPushforwardComposition",
    "OAI.AlgebraicTopology.Kunneth.CupPullbackSingular",
    "OAI.AlgebraicTopology.Kunneth.Add",
    "OAI.Analysis.HodgeTheory.Decomposition.Constructions",
    ag+"CycleClass.Thom.GeometricTrace",
    ag+"HodgeConjecture.MainSubmission"]
deps={}
def file_name(m):
    return root / (hc if m.startswith("HodgeConjecture.") else "") / (m.replace(".","/")+".lean")
def module_imports(f):
    txt=f.read_text()
    # The headers in this checkout use one import per line.
    return re.findall(r"(?m)^[ \t]*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?((?:OAI|Lean|Mathlib|HodgeConjecture|Batteries|Std|Aesop|Qq|ProofWidgets|ImportGraph|ComparatorChallenges)(?:\.[^\s/-]+)?)",txt)
def imports(m):
    if m not in deps:
        f=file_name(m)
        if not f.exists():
            return None
        deps[m]=module_imports(f)
    return deps[m]
def walk(m):
    stack=[m];seen=set();missing=set();external=set()
    while stack:
        x=stack.pop()
        if x in seen or x in missing: continue
        if not x.startswith(("HodgeConjecture.","OAI.","ComparatorChallenges.")):
            external.add(x.split(".")[0]);continue
        edge=imports(x)
        if edge is None:
            missing.add(x);continue
        seen.add(x);stack.extend(edge)
    return seen,missing,external
if __name__ == '__main__':
    allmissing=set()
    out={}
    for m in targets:
        seen,miss,external=walk(m)
        out[m]=dict(local_modules=len(seen),unresolved_local=len(miss),external_roots=sorted(external))
        allmissing.update(miss)
        print(m,len(seen),len(miss),','.join(sorted(external)))
    if allmissing:
        print("Missing groups",collections.Counter(".".join(x.split(".")[:3]) for x in sorted(allmissing)).most_common(24))
    if len(sys.argv)>2:
        dest=pathlib.Path(sys.argv[2])
        dest.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
        if allmissing: dest.with_suffix(".missing").write_text("".join(str(file_name(x).relative_to(root))+"\n" for x in sorted(allmissing)))
