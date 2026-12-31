# Geometric construction for Theorem 1

## Scope

The paper uses a maximal-rank construction followed by specialization. The older [theorem_one_bridge](TheoremOne.lean) asks for a seed uniformly for every marked surface in its input type. We keep it as a reusable lemma. There are now two routes through the maximum-rank case and a separate Baire step. Neither proves existence of the required OG10 family.

* [seed_from_geometry](SeedConstruction.lean) proves the original `Seed` conclusion under geometric inputs. It obtains the first cycle by composing the source K3 comparison with the moduli kernel and the second from a resolved graph. The maps preserve the common marked period by an injective complexification comparison.
* [theorem_one_composite](CompositePeriod.lean) avoids a marking or pairing on the tenfold altogether. It compares the final period on the two surfaces. This route establishes a conclusion about their correspondence without implying the existence of either individual similarity in the original seed.
* [direct_surface_test](SurfaceCriterion.lean) compares with an arbitrary specified linear isomorphism when the actual two surfaces are available as endpoints. It requires no isometry theorem. It does require the projected period equation with those endpoints.

## The calculation

Let \(A\) be the moduli K3 and \(F\) the K3 obtained from a fixed component. Write \(j:R\to X\), \(b:R\to F\) for the two maps from a smooth surface, and \(a\in H^4(A\times X,\mathbf Q)\) for the proposed moduli kernel. The map tested in [throughOn](CompositePeriod.lean) is

\[
 D(v)=b_*j^*p_{X*}\big(a\smile p_A^*v\big).
\]

[ResolvedGraph](ResolvedGraph.lean) constructs \((j,b)_*[R]\) and proves its action is exactly \(b_*j^*\). [Composition](Composition.lean) then produces a finite rational cycle realizing \(D\). We do not assume a composition axiom. The conclusion concerns actions on cohomology and gives no uniqueness modulo rational equivalence.

The first kernel has two possible certificates.

1. [SegreKernel](SegreKernel.lean) takes rational sums of
   \(\pi_*\xi^{k+2}-\tfrac12(\pi_*\xi^{k+1})^2\)
   for proper maps of relative dimension \(k\) between smooth projective varieties and rational Hodge divisor classes \(\xi\). The formula is motivated by quotient projectivization of a rank \(k+1\) bundle. Algebraicity of this expression is proved directly. Identification with the twisted Mukai construction is still required.
2. [RootSplitting](RootSplitting.lean) accepts a pullback on which the proposed cohomological kernel splits as a rational sum of squares of Hodge divisors. A complementary algebraic test class has pushforward a nonzero multiple of the unit. The projection formula descends algebraicity. The actual splitting space, test class and equality have to be supplied.

These constructions use the unconditional [Lefschetz theorem](Lefschetz.lean). Neither asks for an algebraic representative of \(a\) as input.

## What the single-period test proves

In a rational basis \(e_i\) of the marked space, write a generator of \(H^{2,0}(A)\) as \(\omega=\sum c_i e_i\) in the complexified marking. [SurfacePeriods](SurfacePeriods.lean) derives rational linear independence of the \(c_i\) for a marking by the annihilator of curves. A rational linear relation extends to a rational functional on all of \(H^2\), represented by a rational class by duality. It annihilates both off-diagonal Hodge pieces by conjugation. Hodge decomposition and Lefschetz make it a divisor class, which vanishes as a functional on the marked space.

For a proposed rational map \(L\) into the target marking it suffices to check

\[
 \sum_i c_i\,\pi D(e_i)=\sum_i c_i\,\pi L(e_i)
\]

in complex cohomology for some rational endomorphism \(\pi\) whose kernel lies in the divisor span. The equation uses the actual rational normalization. Proportionality by an unspecified complex number is insufficient. Rational evaluation and independence show the difference lands in divisor classes. [CycleOrthogonality](CycleOrthogonality.lean) proves algebraic kernels preserve the annihilator of curve classes, using their transposed action on complementary cycles. Nondegeneracy of the marked form then forces that difference to vanish. [period_criterion](SurfaceCriterion.lean) proves both directions for a fixed rational cycle.

## Where the proof stops

The formal `K3` parameter is a predicate on marked surfaces. It carries no period theorem or moduli existence theorem. A marking in the original interface also permits an unspecified ambient pairing. For surfaces [IntersectionMarked](SurfaceCriterion.lean) makes the required cup-product identification explicit and implies the curve criterion. The separate-leg route also needs the analogous curve criterion for the marked tenfold.

To apply the composite route to the manuscript one must still construct the two placed K3s with the specified period and multiplier, the OG10 tenfold, the two maps from the resolved fixed surface, the algebraic data for the first kernel, and the projected period identity. In particular the normalization lemma uses proportionality and the orbit integral as hypotheses. It does not derive these from a symplectic automorphism. The two comparisons with the prescribed K3s also use the K3 isometry input.

[Specialization](Specialization.lean) proves the rank bounds 15, 11 and 7 from the stated quadratic embeddings and the countable Baire argument for a fixed chart. Its general-fiber coordinate space has maximum rank and can differ from the center's. The existence of the chart, the countable proper cycle parameter spaces, analytic continuation of their images, coverage and specialization of the class are explicit inputs. The Baire argument alone does not construct these objects.

## Reuse audit

The pinned OpenAI library supplies geometric cycle classes, pullback, cup product, proper pushforward, Poincaré and universal-coefficient duality, Hodge decomposition, conjugation and degree-two algebraicity. Mathlib supplies tensor products, linear algebra and Baire category. The [OpenAI Chern character module](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/CycleClass/ChernCharacter.lean) uses a separate abstract cohomology and splitting interface. We did not import its power sums as geometric Betti classes. The local MathFrontier files on Mukai obstructions and numerical inequalities do not provide universal families. No matching Lean construction of OG10 moduli, the fixed-component deformation, or Buskin algebraicity was located in the inspected sources. The search included the pinned upstream file tree, the available algebraic-geometry modules, the local MathFrontier project and the pinned mathlib source.
