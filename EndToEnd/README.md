# OG10 verification work in progress

[Dependency audit](REUSE.md) · [Lean bridge](OG10Bridge.lean) · [Actions](Actions.lean) · [Witt extension](Witt.lean) · [Transcendental](Transcendental.lean) · [Orthogonal invariants](OrthogonalInvariants.lean) · [Orientation](Orientation.lean) · [Dependency report](verification.txt)

This is a separate build using Lean 4.34.1, the release pinned by the OpenAI library. It leaves the standalone `OG10/` companion's toolchain (Lean 4.37.0-rc2) unchanged. This work does **not** give end-to-end proofs of the two paper theorems; it serves as the scheme-level companion suite described in the paper's Verification and provenance section.

## Order-two and order-five parity and extension checks

* [OrbitTwo.lean](OrbitTwo.lean) formalizes the order-two involution, reducible-pencil affine equations, quadratic quotient separability, exact two-element orbit fibers, the factor-of-two pullback of the holomorphic two-form, and the truncated K3 Mukai ring inverse-twist $B$-field cancellation identity of Lemma `kernel`.
* [OrbitFive.lean](OrbitFive.lean) formalizes the order-five genus-five pencil affine equations, quintic quotient separability, exact five-element orbit fibers, and the factor-of-five pullback of the holomorphic two-form.
* [UnconditionalBounds.lean](UnconditionalBounds.lean) formalizes the codimension budgets for Corollary `unconditional`, the exact $\mathbf{Q}_3$ non-representation of $3$ by $\langle 1,1,6\rangle$ (versus representation by $\langle 1,2,3\rangle$), the Fujiki obstruction $105m^4 \neq 210$ on $F_8$ and match on $F_4$, and the extended $K3^{[m]}$/GM4/GM6 mixed-product row-bound theorem (`theorem_extended_mixed_products`).

## Relative Picard and Chern comparison

[Construction, calculation and remaining assumptions](PICARD-MUKAI.md)

The [relative chart ideals](OrbitOverlap.lean) agree after Laurent extension. The [glued class calculation](GluedOrbit.lean) separates orbits on eligible fibers. [OrbitLeading](OrbitLeading.lean) proves the leading graph sum modulo codimension three from a sequence of sheaves. [MukaiSheaf](MukaiSheaf.lean) and [FamilyCentral](FamilyCentral.lean) give the action and central certificate for a supplied projective family under explicit comparison hypotheses. The specific global family and the interoperation of the two Betti models remain open.

## Order three

[Explicit chart, Mukai calculation and remaining geometric inputs](ORDER-THREE.md)

The [rank-eleven proof](OrbitSpread.lean) for multiplier three bypasses `Seed` and `CompositeTest` under the hypotheses in [ChartTransfer](ChartTransfer.lean) and [OrbitMultiplier](OrbitMultiplier.lean). It does not construct the required projective family. [OrbitCentral](OrbitCentral.lean) gives an alternative numerical central certificate from specified chart evaluations. The [surface action theorem](SurfaceAction.lean) and [nonzero test](NonzeroTest.lean) can be used independently.

## Geometric seed

[Construction, verification boundary and reuse audit](SEED.md)

The [seed construction](SeedConstruction.lean) reduces the two correspondence witnesses to a placement, geometric data and projected period checks. The [composite route](CompositePeriod.lean) bypasses the intermediate marking. The [surface criterion](SurfaceCriterion.lean) tests a specified rational action by one projected complex period. [Specialization](Specialization.lean) separates the maximum-rank construction from the countability argument at lower rank.

Constructing the OG10 family, verifying the period calculation for the actual family and supplying the specialization chart remain open in this Lean development.

## Priority 1

The dependency expansion includes the degree-two proof for all smooth integral projective varieties over ℂ. The build and axiom checks cover the following results.

* [RationalFilter](RationalFilter.lean) checks that the rational comparison is fixed under complex conjugation. For rational classes in degree 2p this reduces the original pair of filtration conditions to membership in Fᵖ.
* [Lefschetz](Lefschetz.lean) uses the imported unconditional degree-two theorem and compares the algebraic images in both cohomology models. `lefschetz_one_one` has conclusion `HC X 1`. The finite divisor witness uses the original scheme points. `ns_eq_pure11` and `transcendental_eq_pure11_ortho` use the transported native pure Betti subspace. The reverse comparison from this subspace into the holomorphic hypercohomology filtration remains an independent obligation.
* [KernelBetti](KernelBetti.lean) constructs A × B and A × (B × C), their projections and the action on H². [Geometric](Geometric.lean) pulls the kernels to the triple product, takes the cup product and pushes a finite intersection representative to A × C. The equality is in cohomology. There is no claim of uniqueness of cycles modulo rational equivalence.
* [Gysin](Gysin.lean), [TraceChange](TraceChange.lean) and [Composition](Composition.lean) address compatibility of the action. The trace argument uses Künneth to eliminate the terms below top degree on A. The surviving maps are compared on the one-dimensional rational top cohomology of A. A single rational rescaling suffices for all vectors. This distinction matters because the unscaled convolution and a cycle realizing a composite operator have different specifications.
* [TheoremOne](TheoremOne.lean) uses markings on actual NS-orthogonal cohomology and the paper's three rational quadratic spaces. An intermediate tenfold X and surface F give the products S₁ × X, X × F, S₁ × F, F × S₂ and S₁ × S₂. The source dimensions force the respective codimensions 2, 10, 2, 2 and 2. `Seed` asks for the first two geometric correspondences. `IsometryInput` asks for algebraicity of period-compatible K3 isometries. These are explicit assumptions. The abstract K3 predicate, the identifications of the ambient forms and the construction of the marked varieties still need geometric proofs.

## Earlier modules

* `OG10Bridge.HC` uses the actual Hodge filtration and algebraic cycle span on a smooth integral complex projective scheme. `hc_iff_finite` gives the equivalent statement using finitely supported rational sums of codimension-p irreducible components. There is no assumption that the variety is abelian or has complex multiplication.
* `OG10Bridge.transfer` descends actual Hodge-class membership along a specified splitting. `OG10Bridge.products` proves the mixed-product implication for a span of generators with actual rational cycle witnesses for the paired images and supplied alternation and row-symmetry data for the remaining terms. It still needs the geometric splitting and the invariant theory.
* `OG10Bridge.compose_cycles` proves that a composition law on pairs of irreducible generators extends to rational cycles, returning a finite cycle. The action maps and the generator-level law remain hypotheses. Preservation of the cycle subspace is weaker than being induced by a correspondence. The file keeps the two properties distinct.
* `OG10.Witt.extend` proves extension of isometric embeddings of a nondegenerate finite-dimensional rational space by reflections. `OG10Bridge.comparison_on_full_lattice` combines this with similarity cancellation to extend the comparison on the marked ambient rational vector space. It gives no integrality claim or algebraicity theorem for a K3 Hodge isometry.
* [Transcendental.lean](Transcendental.lean) defines `NS X`, `orthoSubmodule`, and `Transcendental X q`, proves the orthogonal splitting `ortho_isCompl` and projector identities (`projD_add_projT`, `projD_idem`, `projT_idem`, `projD_comp_projT`, `projT_comp_projD`, `projD_ortho_projT`), records `h2_ns_eq_hdg`, retains the previous three-support calculation as `legacy_three_support_bridge`, and proves `multiplier_composition_bridge` and `eight_multiplier_classes` (`1, 2, 3, 5, 6, 10, 15, 30`).
* [OrthogonalInvariants.lean](OrthogonalInvariants.lean) proves `reflect_det_neg_one` and `exists_neg_det_isometry` for `O` vs `SO`, the involution `sign_dichotomy` (`evenPart`, `oddPart`, `comp_evenPart`, `comp_oddPart`), `llv_sign_character_trivial`, the Theorem 2 bridge and specializations (`theorem_two_bridge`, `theorem_two_mult2`, `theorem_two_mult3`, `theorem_two_mult5`), and the Hilbert-scheme staircase bounds (`distinct_pos_sum_ge_triangular`, `distinct_parts_le_of_sum_lt`, `hilbert_single_65`, `hilbert_pair_35`, `theorem_hilbert_products`).
* [Orientation.lean](Orientation.lean) proves `det_eq_one_of_mod_odd_prime` (an integral matrix of determinant `±1` congruent to `I` modulo `p ≥ 3` has determinant `+1`), `odd_rank_neg_det_sign`, and `rank_eleven_neg_det_sign`.

## Rebuild from the parent checkout

Run in this directory with Elan, Git and Python 3 installed.

```sh
sh fetch.sh
lake exe cache get
lake build
python3 verify.py
lake --rehash --no-build build
LEAN_NUM_THREADS=2 lake env leanchecker -v RationalFilter KernelBetti Gysin TraceChange Geometric Composition
LEAN_NUM_THREADS=2 lake env leanchecker -v Lefschetz TheoremOne OAI.AlgebraicGeometry.DivisorClass.Chern.Holomorphic.EnergyContinuousExt
LEAN_NUM_THREADS=3 lake env leanchecker -v ResolvedGraph CycleOrthogonality SegreKernel PeriodDetection ProjectedPeriod SurfacePeriods SeedConstruction RootSplitting
LEAN_NUM_THREADS=3 lake env leanchecker -v Specialization CompositePeriod SurfaceCriterion
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitThree OrbitAlgebra OrbitDivisor MukaiSupport OrbitMukai SurfaceGysin SurfaceAction
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitTrace OrbitMultiplier MukaiBoundary OrbitTransport OrbitScaling OrbitIsometry
LEAN_NUM_THREADS=3 lake env leanchecker -v NonzeroTest MovingThree PeriodQuadric ChartTransfer
LEAN_NUM_THREADS=3 lake env leanchecker -v PencilSections OrbitEvaluation OrbitCentral OrbitSpread
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitPicard RelativeSheets OrbitBaseChange PicardEnds OrbitIdeal OrbitSeparation OrbitFibers
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitDevissage OrbitKTheory OrbitChern QuasiUniversal QuasiFiltration OrbitLeading
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitOverlap PicardIncrements OrbitSixSteps PicardComparison GraphPrime
LEAN_NUM_THREADS=3 lake env leanchecker -v MukaiCharacter MukaiAction MukaiSheaf FamilyCentral
LEAN_NUM_THREADS=3 lake env leanchecker -v OverlapDescent GluedOrbit
LEAN_NUM_THREADS=3 lake env leanchecker -v OrbitTwo OrbitFive UnconditionalBounds
```

The fetch script uses a sparse checkout of the [OpenAI snapshot](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) and verifies the 7,942 external Lean files in [OAI-SHA256SUMS](OAI-SHA256SUMS). The selected files and the existing OG10 and three-square sources are materialized under the ignored `vendor/` directory. A full checkout at the pinned revision can instead be supplied to `python3 prepare.py /path/to/openai-math`. Do not edit the generated copies. The OpenAI sources retain their Apache-2.0 license and authorship notices. See also the [original third-party notice](../NOTICE.md).

To repeat the larger static survey use `python3 closure.py /path/to/openai-math/lean graph.json` with the full relevant source tree. The 7,942-file sparse checkout intentionally omits the larger surveyed targets. The survey is an import-header scan, with overlapping module counts. The build and the explicit Lean dependency checks are separate from that scan.

### Workaround for Lean 4.34.1

The original build spent over 37 minutes on `EnergyContinuousExt`. The adjusted build finished that module in 89 seconds. A stack sample traced it to `LibrarySuggestions.localSymbolFrequencyMap`, then `getFunInfo` and `collectDeps`. This matches [Lean issue 16928](https://github.com/leanprover/lean4/issues/16928). [Lean PR 17021](https://github.com/leanprover/lean4/pull/17021) fixes the traversal in the [4.38 release series](https://lean-lang.org/doc/reference/latest/releases/v4.38.0/).

After checking the pinned hashes, [indexing.py](indexing.py) appends a single Lean command to the generated `EnergyContinuousExt.lean` file. It excludes that namespace from automatic premise suggestions using the [name deny list](https://github.com/leanprover/lean4/blob/v4.34.1/src/Lean/LibrarySuggestions/Basic.lean#L310-L321). This can affect tactic suggestions in importing files. It changes no mathematical declaration, kernel option or theorem statement. The upstream checkout is left untouched. `verify.py` checks the resulting digest, strips exactly the expected suffix in memory and checks the original content against the manifest. Reconsider the adjustment when upgrading Lean and mathlib together.

## Verification record

On Lean 4.34.1 the `verify.py` axiom report ([verification.txt](verification.txt)) covers **424 local theorems and 9 imported declarations** (including the 35 new declarations in `OrbitTwo`, `OrbitFive` and `UnconditionalBounds`). The only dependencies reported are drawn from `propext`, `Classical.choice` and `Quot.sound`, with zero `sorry` placeholders and zero warnings in the local modules. This checks the actual statements, including their explicit hypotheses. In particular `theorem_one_bridge` and `theorem_one_square` still take the geometric inputs described above.

Separate kernel replay (`lake env leanchecker -v`) from compiled imports succeeded for the original eight bridge modules, the adjusted upstream module, all eleven geometric seed modules, the 21 order-three modules, all 24 Picard and sheaf modules, and the three new parity/bound modules (`OrbitTwo`, `OrbitFive`, `UnconditionalBounds`). This is a targeted replay; the full import graph was not replayed from an empty environment. The build replays existing tactic style warnings in `OG10.Lattice` and `OG10.Coordinates`.

## Verification boundary

This suite complements the standalone 57-theorem `OG10/` build as the companion formalization for [paper/og10.tex](../paper/og10.tex). The remaining unformalized inputs are the paper's external geometric theorems: K3 double planes and Torelli/period surjectivity, Gieseker moduli and Perego–Rapagnetta resolutions, the global sheafification of the order-three orbit family, Marquand's contraction and Bakker–Lehn equivariant deformation arguments, the FGG/Meachan–Zhang moduli criteria, K3 isometry algebraicity (Buskin), relative Hilbert-scheme specialization, and the motivic/invariant-theory/Markman inputs for Theorem 3 and Corollary 10. [REUSE.md](REUSE.md) records the initial dependency survey before this expansion.
