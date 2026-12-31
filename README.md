# Hodge similarities from singular O’Grady tenfolds and the Hodge conjecture for mixed products

[Read the paper](paper/og10.pdf) · [LaTeX source](paper/og10.tex) · [Standalone Lean suite](OG10) · [Scheme-level Lean suite](EndToEnd/README.md) · [Dependency report](axioms.log) · [Python checks](checks)

Research preprint. Uladzislau Artsemyeu is the submitting contributor. OpenAI Codex, ChatGPT and Google Antigravity assisted with the research. The contributor reviewed the statement and scope only. No human authorship or human verification of the full proof is claimed. The paper has not been independently refereed.

## What the paper claims

A fixed surface on a singular model of an O’Grady tenfold gives a correspondence after deformation. A second exceptional class is selected by an integral isometry. Its invariant projection has positive square. This yields K3 Hodge similarities on the rational quadratic loci of Theorem 1.

| Multiplier | Maximum transcendental rank | Period dimension | OG10 factors alone up to |
|---|---:|---:|---:|
| 2 | 15 | 13 | 7 |
| 3 | 11 | 9 | 5 |
| 5 | 7 | 5 | 3 |

By local–global arguments (Corollary 2), Theorem 1 yields unconditional algebraicity of multiplier-2 similarities for all projective K3 surfaces with **ρ(S₁) ≥ 10** (and away from a single Q₃-class at ρ = 9: det T ∈ Q₃ˣ² and h₃(T) = −1), and of multiplier-3 similarities for **ρ(S₁) ≥ 13** (already reached in rStation 88, with complementary rank-10 tests and new rank 11). A scope remark summarizes the non-induced prime-order OG10 involutions of Marquand–Muller, including the Fujiki obstruction on the 8-dimensional Prym component of the rank-18 `E₆(-2)` involution.

Theorem 3 concerns paired periods with rational scalar Hodge endomorphisms and an algebraic similarity. For the indicated classical tenfolds, K3s and cubic fourfolds, the bound is **2a + b < r** with a tenfolds, b other factors and transcendental rank r. Corollary 10 extends this to projective `K3^[m]`-type manifolds (in particular `K3^[2]`-type fourfolds with weight 1) and smooth Gushel–Mukai fourfolds and sixfolds whose associated double EPW sextic is smooth. The embedding conditions in Theorem 1 and the association hypotheses in Theorem 3 are essential to the scope. The general Hodge conjecture and the determinant cycle for all powers remain open here.

## What is machine checked

**Partial formalization (two complementary Lean suites).** Neither main theorem has an end-to-end Lean proof: the geometric moduli, contraction, deformation, global sheaf realization, Buskin isometry, motivic, invariant-theory and Markman inputs remain mathematical arguments in the paper.

1. **Standalone `OG10/` companion (Lean 4.37.0-rc2):** verifies 57 local theorems plus the imported Gauss–Legendre result in the [inventory](Audit.lean), with only standard Lean axioms and no placeholders.
2. **Scheme-level `EndToEnd/` suite (Lean 4.34.1):** verifies **424 local theorems and 9 imported declarations** ([report](EndToEnd/verification.txt), [guide](EndToEnd/README.md)), covering unconditional Lefschetz (1,1), geometric H² cycle composition, the single-period criterion, countable Baire specialization, order-3 two-chart glued Picard separation and K₀/Chern-character Mukai calculation, order-2 and order-5 chart/separability/orbit/two-form parity plus inverse-twist B-field cancellation, and the arithmetic/row-count checks for Corollary 2, the non-induced Fujiki comparisons and Corollary 10.

| Module | Scope |
|---|---|
| [Arithmetic](OG10/Arithmetic.lean) | Three unbounded families of integral witnesses, parity and rank budgets |
| [Coordinates](OG10/Coordinates.lean) | Doubled E8 coordinates, two null vectors, five-cycle incidence and the period coefficient |
| [Lattice](OG10/Lattice.lean) | Integral transvection, inverse, exceptional pairing, scaled-plane projection and the order-five Gram kernel |
| [Orbits](OG10/Orbits.lean) | Branch identities, affine singularity contradiction, genus and dimension arithmetic, form normalization |
| [Products](OG10/Products.lean) | Sign detection, alternating-row cancellation, span and retraction implications, the square obstruction |
| [Transport](OG10/Transport.lean) | Similarity composition and cancellation in common rational coordinates |
| [Unified](OG10/Unified.lean) | Normal data for all allowed parameters and conditional realization theorem |

Read the hypotheses of `OG10.uniform_transfer` and `OG10.mixed_products`. In particular, the first assumes the geometric realization data and isometry principle. The latter assumes a splitting, the invariance comparison and the form of the generators. The interface uses vector spaces and predicates. It does not define the moduli spaces or the cycle class map in Lean. The contractions, deformation and period arguments, moduli interpretation and twisted descent, and motivic and representation-theoretic inputs are justified in prose. They include dependencies on [Marquand](https://arxiv.org/abs/2612.31503) and [Zheng](https://hexagonmath.org/2612.05998v1).

## Reproduce

Use the pinned Lean toolchain and Lake. The first run downloads mathlib and its packages. The vendored three-square proof is described in [NOTICE.md](NOTICE.md).

```sh
lake exe cache get
lake build
lake env lean Audit.lean > local-axioms.log
python3 scripts_audit.py --log local-axioms.log
python3 -B checks/replay.py
```

The Python scripts use the standard library, Python 3.10 or later. They compare finite lattice, pencil, local Hasse-invariant, LLV graded Betti-trace, Fujiki and intersection calculations (including `checks/bounds_and_involutions.py`) to the supplied transcripts. The standalone `OG10/` build was tested with Lean 4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The upstream three-square proof emits deprecation warnings on this toolchain. The `EndToEnd/` build was tested separately on Lean 4.34.1 (see [EndToEnd/README.md](EndToEnd/README.md)).

Build the paper with pdfLaTeX.

```sh
cd paper
pdflatex -halt-on-error og10.tex
pdflatex -halt-on-error og10.tex
```

[License and attribution](LICENSE.md)
