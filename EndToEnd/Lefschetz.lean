import Transcendental
import RationalFilter
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Algebraicity
import OAI.AlgebraicGeometry.ComplexMultiplication.Reference.IntrinsicCycleSpan
import OAI.AlgebraicGeometry.ComplexMultiplication.Reference.ComponentComparison
import OAI.AlgebraicGeometry.CycleClass.Thom.GeometricTrace
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleClasses
import OAI.AlgebraicGeometry.Resolution.Blowups.Strong
import OAI.AlgebraicGeometry.Cycles.Functoriality.Resolution
import OAI.Analysis.HodgeTheory.Decomposition.Constructions

/-! No group law or CM hypothesis. The two comparisons here concern algebraic
images in every degree and Hodge classes in degree two, respectively. -/
noncomputable section
namespace OG10Bridge
open AlgebraicGeometry
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
attribute [-instance] OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.instTopologicalSpace

variable (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X]
abbrev nativeVariety := BundledAbelianBridge.originalIntegralProjectiveVariety X
abbrev betti (p : ℕ) := EvenHodgeClasses.originalEvenBettiBridge X p

/-- The two normalizations give exactly the same rational span.
The native class of one component may differ by a nonzero scalar. -/
theorem mem_algebraic_iff_native (p : ℕ) (a : H^(2*p)(X; ℚ)) :
    a ∈ algebraic X p ↔ (betti X p).symm a ∈ (nativeVariety X).geometricAlgebraicClasses p := by
  constructor
  · let U := ((nativeVariety X).geometricAlgebraicClasses p).comap (betti X p).symm.toLinearMap
    suffices h : algebraic X p ≤ U from fun ha => h ha
    unfold algebraic
    rw [originalCycleClassSpan_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [← ComponentComparison.originalComponentClass_comparison X p x]
    apply U.smul_mem
    change (betti X p).symm (betti X p _) ∈ (nativeVariety X).geometricAlgebraicClasses p
    rw [LinearEquiv.symm_apply_apply]
    refine ⟨Finsupp.single (DimensionCycleSupports.originalDimensionSupport X p x) 1, ?_⟩
    rw [← CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
      Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.rationalCycleClass_single, one_smul]
  · rintro ⟨z, hz⟩
    have hm := IntrinsicCycleSpan.originalNativeCycle_mem_span X p
      (ComponentComparison.originalComponentClass_comparison X p) z
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric,
      hz, (betti X p).apply_symm_apply a] at hm
    exact hm

/-- The literal original challenge in codimension one. -/
theorem lefschetz_one_one : HC X 1 := by
  intro a ha
  exact (mem_algebraic_iff_native X 1 a).mpr
    (HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional
      (nativeVariety X) _ (EvenHodgeClasses.originalHodgeClass_native X 1 a ha))

theorem divisor_witness (a : H^(2*1)(X; ℚ)) (ha : a ∈ Hdg^1(X; ℚ)) :
    ∃ z, originalCycleClassMap X 1 z = a :=
  (hc_iff_finite X 1).mp (lefschetz_one_one X) a ha

/-- The cycle direction uses resolution, the resolved class formula and
Hodge decomposition, as in OpenAI's CMReduction.Established.cycles. -/
theorem geometric_classes_hodge : CMKnownResults.CM.KnownResults.CycleClassesAreHodge :=
  HodgeConjecture.CMVariety.CycleClasses.CM.Abelian.cycleClassesAreHodge_of_geometric_inputs
    Resolution.Blowups.Strong.Construction.resolution_of_singularities
    Cycles.Functoriality.Resolution.Construction.cycleClass_of_resolution
    OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration

/-- Pull the native pure Betti subspace back to the original cohomology. -/
abbrev pure11 := ((nativeVariety X).rationalHodgeClasses 1).comap (betti X 1).symm.toLinearMap

theorem ns_eq_pure11 : NS X = pure11 X := by
  ext a
  rw [NS, mem_algebraic_iff_native]
  constructor
  · exact fun h => geometric_classes_hodge (nativeVariety X) 1 h
  · intro h
    exact HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional
      (nativeVariety X) _ (((nativeVariety X).mem_rationalHodgeClasses 1 _).mp h)

theorem transcendental_eq_pure11_ortho (q : LinearMap.BilinForm ℚ (H^(2*1)(X; ℚ))) :
    Transcendental X q = orthoSubmodule q (pure11 X) := by
  unfold Transcendental
  rw [ns_eq_pure11]

theorem transcendental_annihilates_hdg (q : LinearMap.BilinForm ℚ (H^(2*1)(X; ℚ))) :
    Transcendental X q ≤ orthoSubmodule q (Hdg^1(X; ℚ)) :=
  fun _ hv d hd => hv d (lefschetz_one_one X hd)

/-- Exact residual comparison for the *original* holomorphic filtration.
No reverse filtered comparison is assumed by the preceding results. -/
theorem ns_eq_hdg_iff_filtered : NS X = Hdg^1(X; ℚ) ↔ pure11 X ≤ Hdg^1(X; ℚ) := by
  rw [← ns_eq_pure11]
  exact ⟨fun h => le_of_eq h, h2_ns_eq_hdg X (lefschetz_one_one X)⟩

/-- Rational conjugation eliminates the second filtration condition.
This isolates the outstanding passage from native purity to the
original holomorphic hypercohomology filtration. -/
theorem ns_eq_hdg_iff_first : NS X = Hdg^1(X; ℚ) ↔
    ∀ a ∈ pure11 X,
      OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.fieldToDeRhamCohomologyLinear ℚ X 2 a ∈
        OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.hodgeFiltration X 1 2 := by
  rw [ns_eq_hdg_iff_filtered]
  exact ⟨fun h a ha => (rational_hdg_iff_first X 1 a).mp (h ha),
    fun h a ha => (rational_hdg_iff_first X 1 a).mpr (h a ha)⟩

end OG10Bridge
