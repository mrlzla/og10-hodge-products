# Order three, the orbit and the restriction pairing

Subsequent work on the two-chart isomorphism test and the conditional sheaf comparison is in [PICARD-MUKAI.md](PICARD-MUKAI.md).

## Result and scope

[OrbitSpread](OrbitSpread.lean) gives a conditional multiplier-three version of Theorem 1. Its maximal-rank step is `maximal_three`. Its relative step is `theorem_one_three_spread`. This proof no longer requires a prescribed composite on the transcendental lattices. It uses a geometric presentation, central normalization and period chart instead. Constructing these for the paper's actual projective family is still open in this Lean development.

There are three distinct levels of verification.

1. The affine polynomial equations, derivative, invariant ring, orbit divisor and polynomial section test are explicit calculations over \(\mathbf C\).
2. The graph action and Hodge-theoretic arguments use arbitrary smooth integral projective schemes with the indicated maps and hypotheses. They include actual rational cycle classes.
3. Identifying the first calculation with those projective schemes and constructing the intervening moduli and deformation spaces are additional obligations. Neither an affine quotient nor an abstract class in a product alone makes this identification.

## The explicit chart

On \(Z=1\) take \(w^2=x^6+y^6+1\), \(t=xy\), \(u=x^3\) and \(v=x^3w\). For \(x\ne0\) the two equations become

\[
 C_t:\ v^2=x^{12}+x^6+t^6,\qquad
 E_t:\ v^2=u^4+u^2+t^6 .
\]

* [OrbitThree](OrbitThree.lean) proves the chart identity, separability for \(t\ne0,\ 4t^6\ne1\), and exactly three lifts over every \(u\ne0\). The derivative calculation evaluates the pulled-back form on arbitrary tangent vectors where \(xw\ne0\).
* [OrbitAlgebra](OrbitAlgebra.lean) defines the quotient ring over \(\mathbf C[t,u]\) by adjoining \(v\), then adjoins \(x\) with \(x^3=u\). The resulting triangular presentation has a power basis of rank three. The fixed elements for the specified deck action are the image of the base ring, including over \(u=0\). This is an affine algebra result.
* [OrbitDivisor](OrbitDivisor.lean) encodes the three moving points and \(3P\) as a finitely supported effective divisor. It proves degree six, invariance, and the same fibers as the quotient on this chart for equality of divisors. It also checks the reciprocal chart and the endpoints above zero.
* [PencilSections](PencilSections.lean) proves a rigidity statement for fractions \((a(x)+vb(x))/(x^3-u)\). The stated two coefficient conditions at infinity force \(b=0\) and \(\deg a\le3\). Cancellation at the three opposite lifts forces \(x^3-u\) to divide \(a\). Hence the fraction is constant. The remaining Picard step is to show that each relevant rational section on the smooth projective curve admits precisely this chart description and these regularity properties. Equality of divisors has not been silently replaced by linear equivalence.

The form calculation is

\[
 \frac{du\wedge dt}{v}
       \longmapsto 3\,\frac{dx\wedge dy}{w}.
\]

A nonempty test chart at \(x=y=1,\ w^2=3\) is given by `concrete_orbit_chart` in [OrbitCentral](OrbitCentral.lean). [OrbitEvaluation](OrbitEvaluation.lean) shows how four evaluations on a single tangent pair identify the two period pullbacks on the marked space. This uses one-dimensional holomorphic lines and the rational independence result in [SurfacePeriods](SurfacePeriods.lean). Actual evaluation maps and their naturality in these coordinates are hypotheses of `OrbitReadout`.

## The graph kernel and the multiplier

[OrbitMukai](OrbitMukai.lean) constructs a finite rational cycle representing

\[
 \Gamma_{\rm id}+\Gamma_s+\Gamma_{s^2}+3\Gamma_P-
 \tfrac12(p_1^*D+p_2^*E)^2 .
\]

Here the first projection of the graph is the morphism and the second is the identity, so the convention gives pullback. The constant graph factors through a zero-dimensional scheme. [MukaiSupport](MukaiSupport.lean) proves the pure left, pure right and mixed terms vanish on the curve annihilator. [MukaiBoundary](MukaiBoundary.lean) allows additional external corrections, including the support times a base divisor. It also treats the difference after passing to a resolution when that difference is a divisor class and the relevant intersection pairing separates divisors. The code does not assume that an arbitrary sheaf on the product has this Chern character.

[OrbitTrace](OrbitTrace.lean) proves the trace-pull formula from the pushforward of the unit. [OrbitMultiplier](OrbitMultiplier.lean) applies it to the common resolution with maps \(\pi\) and \(q\) of Betti degrees one and three. For the source vector \(x\) and fixed-surface vector \(y\) supplied there, the normalized equality gives
\[
 q^*y=\pi^*(3x),\qquad 3(y,y)=9(x,x).
\]
Consequently any proportionality on this non-isotropic test has scalar three. The degree-three statement on the projective resolution is a separate hypothesis from freeness of the affine algebra.

[OrbitCentral](OrbitCentral.lean) constructs a numerical central certificate from `OrbitReadout`, the curve markings and degree data, using the explicit graph kernel. To apply it to a geometric family one still has to identify the restriction form evaluated at that vector with the actual fixed-component pairing. The graph calculation alone does not establish this identification with the quasi-universal family.

## Two routes beyond the composite test

[SurfaceGysin](SurfaceGysin.lean) and [SurfaceAction](SurfaceAction.lean) derive preservation of holomorphic two-forms by algebraic kernels with surface target. The argument resolves each irreducible support, uses adjunction of pushforward and pullback against complementary test classes, and then passes to finite rational sums.

* [NonzeroTest](NonzeroTest.lean) and [OrbitScaling](OrbitScaling.lean) recover the earlier composite test from a nonzero marked action if every rational operator preserving the period line is a scalar. This line-stabilizer condition is explicit. It is not asserted for every K3. Rational scaling preserves both geometric kernel certificates.
* [PeriodQuadric](PeriodQuadric.lean), [ChartTransfer](ChartTransfer.lean) and [MovingThree](MovingThree.lean) give the route without the line-stabilizer condition. In a hyperbolic frame \(e,f\), test the second form on \(e+tv-t^2 Q(v,v) f/2\) for \(v\perp e,f\), and on the swapped chart. Vanishing on the two local parts of the null quadric implies proportionality by polynomial identities and polarization. The central calculation fixes the coefficient. [OrbitTransport](OrbitTransport.lean) shows that blowing down a degree-one map with divisorial pushforward kernel preserves the restriction pairing on curve-orthogonal classes. Nondegeneracy and finite dimension make the resulting map a similarity. [OrbitIsometry](OrbitIsometry.lean) proves period compatibility. Two K3 isometry inputs complete the conditional comparison, with no supplied alignment between the moduli K3 and fixed surface.

## Exact remaining inputs

The next meaningful construction is a projective realization of the chart, including the map to the degree-six relative Picard scheme and its stable image, and a comparison between the quasi-universal Chern character and the graph sum. The project still needs the equivariant contraction and deformation, transport of the two rational forms on the invariant space, local period openness in the required charts, and the second moduli presentation giving the geometric kernel. These are represented by explicit inputs, principally `CentralThree`, `ChartData` and `PlacedThree`. The K3 isometry theorem and the geometric chart and parameter spaces for lower-rank specialization remain external as well.

## Reused material

The development uses the existing [pencil arithmetic](../OG10/Orbits.lean), mathlib's polynomial, adjoining-root, differential and linear algebra libraries, and the [seed and Gysin development](SEED.md). In the pinned OpenAI checkout, the [Picard representability work](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/PicardSchemes/Rep.lean) concerns Pic⁰ and the [Chern-character work](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/CycleClass/ChernCharacter.lean) uses a separate cohomology interface. Neither was treated as a proved comparison with the OG10 Mukai map. The actual imports for the Hodge calculation come from the already pinned singular cohomology, cycle resolution, Hodge decomposition and Poincaré pairing modules.
