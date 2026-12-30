# Hodge similarities from singular O’Grady tenfolds and the Hodge conjecture for mixed products

[Read the paper](paper/og10.pdf) · [LaTeX source](paper/og10.tex) · [Lean sources](OG10) · [Dependency report](axioms.log) · [Python checks](checks)

Research preprint. Uladzislau Artsemyeu is the submitting contributor. OpenAI Codex, ChatGPT and Google Antigravity assisted with the research. The contributor reviewed the statement and scope only. No human authorship or human verification of the full proof is claimed. The paper has not been independently refereed.

## What the paper claims

A fixed surface on a singular model of an O’Grady tenfold gives a correspondence after deformation. A second exceptional class is selected by an integral isometry. Its invariant projection has positive square. This yields K3 Hodge similarities on the rational quadratic loci of Theorem 1.

| Multiplier | Maximum transcendental rank | Period dimension | OG10 factors alone up to |
|---|---:|---:|---:|
| 2 | 15 | 13 | 7 |
| 3 | 11 | 9 | 5 |
| 5 | 7 | 5 | 3 |

Theorem 2 concerns paired periods with rational scalar Hodge endomorphisms and an algebraic similarity. For the indicated classical tenfolds, K3s and cubic fourfolds, the bound is **2a + b < r** with a tenfolds, b other factors and transcendental rank r. The embedding conditions in Theorem 1 and the association hypotheses in Theorem 2 are essential to the scope. The general Hodge conjecture and the determinant cycle for all powers remain open here.

## What is machine checked

**Partial formalization.** Lean 4 verifies 57 local theorems plus the imported Gauss–Legendre result in the [inventory](Audit.lean). The dependency audit found only standard Lean axioms. The proofs use no placeholders. The paper's geometric theorems are not formalized end to end.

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

The Python scripts use the standard library, Python 3.10 or later. They compare finite lattice, pencil and intersection calculations to the supplied transcripts. The build was tested with Lean 4.37.0-rc2 and mathlib revision `0c200c9b54fe785fbaeea52be8f47c60245788bc`. The upstream three-square proof emits deprecation warnings on this toolchain.

Build the paper with pdfLaTeX.

```sh
cd paper
pdflatex -halt-on-error og10.tex
pdflatex -halt-on-error og10.tex
```

[License and attribution](LICENSE.md)
