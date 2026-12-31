# The order-three Picard and Mukai calculation

## What the proof now covers

The [glued-fiber theorem](GluedOrbit.lean) separates isomorphism classes of the explicit ideals over the two standard charts. The [filtered leading-term theorem](OrbitLeading.lean) works in the Grothendieck group before any cohomology comparison. The [sheaf-action theorem](MukaiSheaf.lean) derives the normalized graph action for a specified sheaf satisfying the geometric and comparison conditions below.

We have not proved that the actual OG10 quasi-universal family supplies those conditions. This distinction matters because the relative family is first defined on a stable open, whereas the sheaf-action theorem is on a projective product.

## Two-chart construction

Take a commutative ring \(B\) with \(t,u,b\in B\) and
\[
 b^2=u^4+u^2+t^6,\qquad
 u,\;2b,\;2t^3\in B^\times .
\]
The curve on the finite chart is \(y^2=x^{12}+x^6+t^6\). The smooth complex pencil additionally requires \(4t^6\ne1\). These hypotheses separate the two sheets at the selected points. In particular this argument omits the branch values \(b=0\).

* On the finite chart the negative line is represented by
  \[
     I=(x^3-u,y-b)\,(x,y-t^3)^3 .
  \]
  The [invertibility proof](OrbitPicard.lean) multiplies the ideals for opposite sheets and obtains the principal regular ideal of the abscissa. It works over nonreduced parameter rings. The [finite free quotient](RelativeSheets.lean) has basis given by the powers of the abscissa up to the degree of the monic equation, exclusive. The moving part has degree three, and \(P=(0,t^3)\) is added three times. [Base change](OrbitBaseChange.lean) is checked on the affine equations and ideals.
* Set \(z=1/x,\;w=z^6y\) on the other chart. The equation is \(w^2=1+z^6+t^6z^{12}\). The ideal there is \((1-u z^3,w-bz^6)\). [PicardEnds](PicardEnds.lean) proves its invertibility by a Bézout identity. [OrbitOverlap](OrbitOverlap.lean) verifies equality of the extended ideals over the Laurent algebra. The fixed factor becomes the unit ideal on this overlap.
* Over a splitting base, [OrbitSixSteps](OrbitSixSteps.lean) gives six successive positive lines inside the total quotient ring. Their last affine Picard class is the inverse moving ideal class times the inverse fixed ideal class cubed. [PicardIncrements](PicardIncrements.lean) proves the inclusion, exact quotient sequence, and exact annihilator of each quotient. This calculation includes repeated sections. It does not construct the corresponding global sheaf maps on the incidence divisor.

For the complex fibers an isomorphism consists of two linear isomorphisms of the chart ideals and one of the Laurent ideal, commuting with both restriction maps. [OverlapDescent](OverlapDescent.lean) proves that the Laurent transition is equivalent to the weighted polynomial test. In [OrbitSeparation](OrbitSeparation.lean), an isomorphism sends the section \(x^3(x^3-u)\) to \(a(x)+b_1(x)y\) with \(\deg a\le6\) and \(b_1\) constant. Testing the two lifts at zero forces \(b_1=0\). The order-three zero at the fixed point and the three opposite lifts of the moving orbit then force the image to be a nonzero constant multiple of the original section. Linearity and cancellation of a regular element force the entire affine map to be scalar. This recovers both parameters.

Consequently, two eligible points of a fixed pencil fiber yield isomorphic glued ideals exactly when they are in the same three-element orbit. This is stronger than equality of effective divisors. It is a statement in a concrete chart presentation. We still need the identification with the Picard functor of the projective curve and its relative morphism to the stable moduli space. Equality of affine Picard classes alone would not justify the fiber statement.

## Six exact sequences and the leading cycle

[OrbitKTheory](OrbitKTheory.lean) uses the pinned [OpenAI sheaf and K-group definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/CycleClass/K0.lean). A `CartierChain` consists of a conormal line \(L\), the actual support sequence \(0\to L\to\mathcal O\to M_0\to0\), six short exact sequences of finitely presented sheaves, and codimension-two points \(x_i\) representing the reduced graph closures. Each increment is a line twist of the structure sheaf of that closure. Repeated points are allowed. The resolution theorem supplies \(K_0\simeq G_0\) in the smooth projective case.

[OrbitDevissage](OrbitDevissage.lean) adapts the proof of [Lead.fundamental](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/CycleClass/Devissage.lean) to arbitrary finitely presented modules with the given support bound. Twisting does not change stalk lengths. For any supplied chain on a smooth projective scheme, [OrbitLeading](OrbitLeading.lean) deduces
\[
  [M_6]\equiv [\mathcal O]-[L]+\sum_{i=1}^{6}[\mathcal O_{\overline{\{x_i\}}}]
       \pmod{F^3 K_0}.
\]
Here \(F^3\) is generated by primes of codimension at least three. No Betti realization, Hodge conjecture or comparison map is needed for this implication.

## Quasi-universal correction

[QuasiFiltration](QuasiFiltration.lean) proves that flat pullback commutes with the resolution map on the schemes used here. On a flat test space the tested sheaf must admit a filtration whose successive quotients are line twists of the pulled-back orbit family. The tensor product of the roots must identify with the pulled-back determinant, and the test map must detect degree-four cohomology. The filtration is sufficient to derive the K-class equation. No direct-sum decomposition of the auxiliary bundle on the original product is required.

[OrbitChern](OrbitChern.lean) and [QuasiUniversal](QuasiUniversal.lean) apply the [Newton and twisting laws](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/CycleClass/Splitting.lean). [PicardComparison](PicardComparison.lean) proves the second library's projectivity predicate for the same underlying complex schemes used by the OG10 code. [GraphPrime](GraphPrime.lean) proves that the graph of any self-map of the connected smooth projective surface gives a codimension-two prime with multiplicity one. Projection onto the second factor rules out a dimension drop.

Write \(C=p_1^*D+p_2^*E\), \(N=p_2^*H\) for the first Chern class of the auxiliary determinant, and
\[
  K=[\Gamma_1]+[\Gamma_s]+[\Gamma_{s^2}]+3[\Gamma_P]-\tfrac12 C^2 .
\]
For a tested sheaf \(M\) of nonzero similitude \(\rho\), [quasi_character_graph](MukaiCharacter.lean) gives
\[
  \operatorname{ch}_2(M)=\rho K+N\smile C
\]
after the specified Betti comparison. [MukaiSheaf](MukaiSheaf.lean) derives the required support and determinant classes from line-bundle isomorphisms. The correction \(N\smile C\) is external. It acts trivially on the curve annihilator, so the normalized action on invariant classes is \(3\,\mathrm{id}\) in the graph convention. This is not a claim that the unnormalized cohomology classes coincide.

[FamilyCentral](FamilyCentral.lean) supplies the central certificate with the actual resolved character of the **input** sheaf in the character slot, instead of filling that slot with the proposed graph sum. Its chart readout, trace degrees and surface hypotheses remain explicit.

## What must still be constructed

1. **The global sheaf.** Construct the incidence divisor, the sheaf pushforward and all the maps in the Cartier chain. The local ideal calculation has not been sheafified into these maps. The projective statement requires an extension over the bad fibers, or a proof that any additional degree-four boundary terms are harmless. The existence of such an extension is not a consequence of the two-chart calculation.
2. **The actual moduli comparison.** Identify the stable family and the pullback of a quasi-universal sheaf, exhibit the flat test space, its filtration and determinant, and verify the similitude and the sign convention for the normalized Mukai map. A family satisfying these inputs was not constructed.
3. **The Betti models.** The theorem uses the period-relations Betti Chern character with its projective-bundle law and the two low-character vanishings at the graph primes. The latter follow from the supplied strong cycle theory in `sectionLow_of_strong`. The K-theory cycle map in this library is defined via the Chern character of a prime. Agreement with the native geometric class of the reduced support is an input of `BettiTransport`. `ProductTransport` also requires compatibility with cups and first Chern classes on the two projections. These comparisons have not been proved. A smooth projective scheme comparison by itself does not identify its two singular-cochain constructions.
4. **Deformation.** The order-three theorem still requires the fixed-component and period-chart realizations described in [ORDER-THREE.md](ORDER-THREE.md).

The relevant new dependency group is the pinned OpenAI period-relations library. The [FunctionFieldBSD Picard representability code](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/PicardSchemes/Rep.lean) was reviewed but does not directly supply this varying degree-six family. The affine construction instead uses mathlib's invertible modules and Picard group. The implementation uses the same Lean and mathlib pins as the earlier verification.
