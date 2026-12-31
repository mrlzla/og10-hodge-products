# Lean reuse audit for the OG10 manuscript

This is the initial dependency survey. The [current build record](README.md) and [axiom audit](verification.txt) supersede the implementation status below for Lefschetz (1,1), geometric composition and the Theorem 1 interface.

The target is [the main paper](../paper/og10.tex), especially Theorems 1 and 2. This audit distinguishes source matches, successful builds and missing identifications. It does not claim that a search found every private or unindexed formalization.

## Which library to build on

Use the native [OpenAI math snapshot](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) at commit `0364b3e06d1c3b91010358658966a9ae79491f15`, with Lean 4.34.1 and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its scheme-level Betti and algebraic cycle definitions have no CM condition. The last theorem in [MainSolution](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/HodgeConjecture/MainSolution.lean) requires both a group scheme and the specified CM action on first cohomology. It cannot be applied to an OG10 tenfold, a K3 or a cubic fourfold. The full import graph is unnecessary for the statement and for many intermediate proofs.

There are two copies of the foundational material. The [Comparator statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/HodgeConjectureCMAbelianVarieties/HodgeConjecture/Statement.lean) is based on [Paul-Lez/HodgeConjecture](https://github.com/Paul-Lez/HodgeConjecture). The proof-side files under OAI have overlapping declaration names and different import paths. Use them in separate environments. The statement module was built independently. Neither the challenge placeholder nor the CM hypothesis is imported by our bridge. There is no claim of a separate Comparator certificate.

## Reuse by dependency

Counts include the entry module and the repository-local dependencies found by [closure.py](closure.py) at the pin. They exclude mathlib and other external roots. Closures overlap. A count is not an estimate of remaining proof effort. See [the full table](graph.json). Names in the table are relative to [OAI/AlgebraicGeometry](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry) unless prefixed with OAI.

| Entry | Modules | What the source provides |
|---|---:|---|
| ComplexMultiplication.Reference.CycleClassMap | 256 | Finitely supported rational cycles and equality of their image with the actual algebraic span. Compiled. |
| OAI.LinearAlgebra.CliffordAlgebra.KugaSatake | 1 | Linear algebra of the even Clifford action and tensor injectivity. Compiled. No abelian variety, cycle or Kuga–Satake algebraicity theorem here. |
| OAI.AlgebraicTopology.Kunneth.Add | 684 | `kunneth_rational`, `kunneth_hodge` for smooth projective presentations with a binary product cone. |
| OAI.Analysis.HodgeTheory.Decomposition.Constructions | 766 | Analytic Hodge decomposition and filtration. |
| HodgeConjecture.DegreeTwo.Algebraicity | 2,866 | `degree_two_algebraicity_unconditional` constructs a rational divisor cycle on the native integral projective presentation. No abelian hypothesis in that theorem. |
| ComplexMultiplication.Reference.EvenHodgeClasses | 1,446 | Converts the sheaf-cohomology Hodge predicate to the native presentation. |
| ComplexMultiplication.Reference.ComponentComparison | 1,666 | Identifies geometric component classes with the statement classes, accounting for the nonzero normalization. |
| ComplexMultiplication.Reference.IntrinsicCycleSpan | 1,590 | Transports geometric cycles back to the statement span given component comparison. |
| CycleClass.Thom.GeometricTrace | 1,213 | Identifies the two native cycle maps. |
| CycleClass.Thom.Exterior | 1,299 | Geometric external products and compatibility with Betti cup products on a product presentation. |
| CycleClass.Thom.Intersection.Core | 2,137 | Intersection-class formula given an intersection representative. |
| Divisors.LineBundles.Graph.ChowNaturality | 3,010 | Compatibility of Chow graph pullback with Betti pullback. |
| IntersectionTheory.ProjectionFormula.Chow | 1,178 | Cohomological and Chow projection formulas with dimension and presentation data. |
| IntersectionTheory.ProjectionFormula.ChowPushforwardComposition | 176 | Composition for pushforwards of morphisms. A correspondence also needs intersection on the triple product. |
| HilbertScheme.Presentations.ArbitraryClassification | 1,129 | Bounded Hilbert parameter classification. It does not establish specialization of a flat Hodge tensor along the marked analytic period chart. |
| HodgeConjecture.MainSubmission | 33,169 | Full CM end result. Source audited at its entry points, not rebuilt. |

Only the entries explicitly marked compiled and the separate statement build are counted as external builds here. The other entries were inspected in source. The upstream [formalization catalogue](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/formalization.yaml) has no separate Kuga–Satake theorem for the September paper. Searching the full file list and selected source subtrees did not locate a formal OG10 contraction or a K3 Torelli theorem. In particular the CI Torelli files for Mumford–Tate concern different geometric data.

## Other repositories checked

* [The three-square proof](../NOTICE.md) is already used by the unbounded parameter constructions. The original OG10 modules build at the older pin as well.
* The [Witt cancellation file](https://github.com/jonhanke/quadratic_forms_in_lean/blob/main/Lean/QuadraticForms/Future/WittCancellation.lean) contained only a comment in its namespace at inspection. [Witt.lean](Witt.lean) supplies the nondegenerate extension step directly by reflections and mathlib orthogonal bases. It does not assert local-global embedding or integral classification.
* [Hodge-computer](https://github.com/hodge-computer/statement) describes an alternative encoding without the cycle map used here. Switching would require a comparison theorem.
* [Goel's arithmetic models](https://github.com/david44hello/paper_strong_tate_joint_sato_tate_mixed_products/blob/main/lean/MixedSatoTate/Defs/ArithmeticModels.lean) parameterize Hodge and algebraic subspaces and K3 realization data. Tensor calculations may be useful. Treating the input structures as instances for these OG10 families would require geometric proofs.
* [The Fermat and CM atlas](https://github.com/TheLarkInn/fermat-and-cm-hodge-lean4-atlas) and [hodge-tensor](https://github.com/kimihiro64/hodge-tensor) offer finite and abstract results. I did not identify a geometric realization of the missing correspondences there.

## Next dependency order

1. Compose the degree-two theorem with the even Betti bridge, geometric trace and component comparison to get exactly the original degree-two span for arbitrary smooth integral projective presentations. Keep the two cohomology models distinct until these conversions have been made.
2. Instantiate the action of a support in a product via the two projections, Betti cup and the polarized pushforward. Derive the generator composition law using triple products and compatibility of proper pushforward and intersection with the cycle map. Build the actual transcendental summand as an orthogonal complement to divisor classes.
3. Prove the general product theorem conditional only on the two algebraic geometric decompositions. Remaining representation inputs include Zarhin's Hodge group theorem, the orthogonal invariant theorem, the LLV decomposition and its sign comparison. The Young-symmetry modules found in the repository are not those theorems.
4. For the similarity theorem, construct the double planes and relative Picard maps, stability and tangent computations, the OG10 resolutions and geometric Mukai maps. Continue through the wall, contraction, analytic deformation, local period, fixed-component and twisted descent arguments, K3 isometry algebraicity and specialization. The project still needs these results tied to the actual geometry. Replacing them by declared axioms would change the verification claim.

The first two items permit useful intermediate builds while the deeper geometry is developed. Neither the paper nor the public deposit should describe the present project as an end-to-end verification.
