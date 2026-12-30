# OG10 verification work in progress

[Dependency audit](REUSE.md) · [Lean bridge](OG10Bridge.lean) · [Actions](Actions.lean) · [Witt extension](Witt.lean) · [Dependency report](verification.txt)

This is a separate build using Lean 4.34.1, the release pinned by the OpenAI library. It leaves the original paper companion's toolchain unchanged. This work does **not** give end-to-end proofs of the two paper theorems.

## What was implemented

* `OG10Bridge.HC` uses the actual Hodge filtration and algebraic cycle span on a smooth integral complex projective scheme. `hc_iff_finite` gives the equivalent statement using finitely supported rational sums of codimension-p irreducible components. There is no assumption that the variety is abelian or has complex multiplication.
* `OG10Bridge.transfer` descends actual Hodge-class membership along a specified splitting. `OG10Bridge.products` proves the mixed-product implication for a span of generators with actual rational cycle witnesses for the paired images and supplied alternation and row-symmetry data for the remaining terms. It still needs the geometric splitting and the invariant theory.
* `OG10Bridge.compose_cycles` proves that a composition law on pairs of irreducible generators extends to rational cycles, returning a finite cycle. The action maps and the generator-level law remain hypotheses. Preservation of the cycle subspace is weaker than being induced by a correspondence. The file keeps the two properties distinct.
* `OG10.Witt.extend` proves extension of isometric embeddings of a nondegenerate finite-dimensional rational space by reflections. `OG10Bridge.comparison_on_full_lattice` combines this with similarity cancellation to extend the comparison on the marked ambient rational vector space. It gives no integrality claim or algebraicity theorem for a K3 Hodge isometry.

## Rebuild from the parent checkout

Run in this directory with Elan, Git and Python 3 installed.

```sh
sh fetch.sh
lake exe cache get
lake build
python3 verify.py
```

The fetch script uses a sparse checkout of the [OpenAI snapshot](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) and verifies the 257 external Lean files in [OAI-SHA256SUMS](OAI-SHA256SUMS). The selected files and the existing OG10 and three-square sources are materialized under the ignored `vendor/` directory. A full checkout at the pinned revision can instead be supplied to `python3 prepare.py /path/to/openai-math`. Do not edit the generated copies. The OpenAI sources retain their Apache-2.0 license and authorship notices. See also the [original third-party notice](../NOTICE.md).

To repeat the larger static survey use `python3 closure.py /path/to/openai-math/lean graph.json` with the full relevant source tree. The 257-file sparse checkout intentionally omits the larger surveyed targets. The survey is an import-header scan, with overlapping module counts. The build and the explicit Lean dependency checks are separate from that scan.

## Verification record

The research host built the original OG10 modules, the independent Comparator statement, the 256-module proof-side cycle-class closure, and the standalone Clifford module at the pinned release. The final package was checked with the compiled dependency cache and the same project sources. Lake completed 9,188 build jobs including dependency and cached jobs. The report covers 18 new local theorems and three imported declarations. The only reported axioms are propext, Classical.choice and Quot.sound. The build emits a harmless unused-section-variable warning for kill_volume and upstream warnings on the old toolchain. The module sets are not counts of newly proved geometric theorems.

## Limits

The bridge does not supply a formal construction of a product of the specific paper varieties, a cycle for the geometric orbit map, the O'Grady contraction, the moduli interpretation or a proof of the required invariants theorem. The abstract input of the original `OG10.uniform_transfer` is still open. The next steps and their concrete dependency paths are in [REUSE.md](REUSE.md).
