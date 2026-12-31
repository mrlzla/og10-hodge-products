import ProjectedPeriod

/-! No independent-coordinate assumption is needed on the source
surface once the marking is identified by intersection with curves. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.Cycles.Functoriality
open CategoryTheory.Limits CartesianMonoidalCategory
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Poincare.CM.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions

variable (V : Variety) (hd : V.complexDimension = 2)
include hd

theorem surface_duality (f : Even V 1 →ₗ[ℚ] ℚ) :
    ∃ a : Even V 1, ∀ b : Even V 1, testQ V 2 1 (by omega) b a = f b := by
  let Z := Betti.Scheme.schemePointSpace V.toOver
  let H := ((Evaluation.singularScalarChains (R := ℚ) Z).homology 2 : Type)
  let e : Even V 1 ≃ₗ[ℚ] Module.Dual ℚ H :=
    UniversalCoefficient.singularUniversalCoefficientEquiv Z 2
  let d : Even V 1 ≃ₗ[ℚ] H := (V.poincareDuality 2 2 (by omega)).toLinearEquiv
  let : FiniteDimensional ℚ (Even V 1) :=
    OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite V 2
  let : FiniteDimensional ℚ H := Module.Finite.equiv d
  obtain ⟨z, hz⟩ := (Module.evalEquiv ℚ H).surjective (f.comp e.symm.toLinearMap)
  obtain ⟨a, rfl⟩ := d.surjective z
  refine ⟨a, ?_⟩
  intro b
  have he := LinearMap.congr_fun hz (e b)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at he
  unfold testQ
  rw [← evaluation_duality _ (by omega), nativePoincareData_even V 1]
  exact he

omit hd in
def surfacePeriod {n : ℕ} (c : Fin n → ℂ) (v : Fin n → Even V 1) : V.complexCohomology 2 :=
  ∑ k, c k • (show V.complexCohomology 2 from V.rationalCohomologyInclusion 2 (v k))

theorem surface_period_eval {n : ℕ} (a : Even V 1) (c : Fin n → ℂ) (v : Fin n → Even V 1) :
    ProjectivePairing.CM.Abelian.projectiveComplexPairing V 2 2 (by omega)
      (V.rationalCohomologyInclusion 2 a) (surfacePeriod V c v) =
      ∑ k, testQ V 2 1 (by omega) (v k) a • c k := by
  rw [ProjectivePairing.CM.Abelian.projectiveComplexPairing_rational_cap]
  unfold surfacePeriod
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  unfold testQ
  rw [← evaluation_duality _ (by omega), nativePoincareData_even V 1]
  exact evaluateComplexOnRationalHomology_smul_rational _ _ _ _ _

omit hd in
theorem surface_period_conj {n : ℕ} (c : Fin n → ℂ) (v : Fin n → Even V 1) :
    bettiConjugation V.presentation 2 (surfacePeriod V c v) =
      surfacePeriod V (fun k => star (c k)) v := by
  unfold surfacePeriod
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smulₛₗ]
  exact congrArg (fun z : V.complexCohomology 2 => star (c k) • z)
    (ComplexMultiplication.ProjectiveRationalFilteredClasses.projectiveBettiConjugation_rational_positive
      V.presentation 1 (v k))

/-- A rational class orthogonal to a spanning holomorphic form is algebraic.
The second off-diagonal test follows by conjugation. -/
theorem algebraic_of_surface_relation {n : ℕ} (c : Fin n → ℂ) (v : Fin n → Even V 1)
    (line : V.pureBettiSubspace 2 0 = Submodule.span ℂ {surfacePeriod V c v})
    (a : Even V 1) (hz : ∑ k, testQ V 2 1 (by omega) (v k) a • c k = 0) :
    a ∈ V.geometricAlgebraicClasses 1 := by
  let φ := ProjectivePairing.CM.Abelian.projectiveComplexPairing V 2 2 (by omega)
    (V.rationalCohomologyInclusion 2 a)
  have he : φ (surfacePeriod V c v) = 0 := (surface_period_eval V hd a c v).trans hz
  have he' : φ (surfacePeriod V (fun k => star (c k)) v) = 0 := by
    refine (surface_period_eval V hd a _ v).trans ?_
    simpa only [star_sum, star_smul, star_trivial, star_zero] using congrArg star hz
  have hp : hodgePiece V.presentation 2 ⟨(2,0),rfl⟩ = Submodule.span ℂ {surfacePeriod V c v} :=
    (IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace V 2 0).trans line
  have hdim : (1+1)+(1+1) = 2*V.complexDimension := by omega
  apply HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional V a
  apply Pairing.CM.Abelian.mem_diagonal_of_annihilates_offDiagonal
    (ProjectivePairing.CM.Abelian.projectiveComplexPairing V 2 2 hdim)
    (V.pureBettiSubspace 1 1) (Decomposition.CM.Abelian.offDiagonalBettiSubspace V 1)
    (V.pureBettiSubspace 1 1) (Decomposition.CM.Abelian.offDiagonalBettiSubspace V 1)
    (Decomposition.CM.Abelian.diagonal_sup_offDiagonal
      OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration V 1)
    (Decomposition.CM.Abelian.diagonal_sup_offDiagonal
      OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration V 1)
    (ProjectivePairing.CM.Abelian.projectiveComplexPairing_left_nondegenerate V 2 2 hdim)
    (CycleOrthogonality.CM.Abelian.projectivePairing_diagonal_offDiagonal V 1 1 hdim)
    (CycleOrthogonality.CM.Abelian.projectivePairing_offDiagonal_diagonal V 1 1 hdim)
  apply Decomposition.CM.Abelian.linearMap_eq_zero_on_offDiagonal V 1 φ
  intro i hi y hy
  have hn := (Decomposition.CM.Abelian.bidegree_ne_diagonal_iff 1 i).mp hi
  have cases' : i = ⟨(2,0),rfl⟩ ∨ i = ⟨(0,2),rfl⟩ := by
    have h := i.property
    by_cases h0 : i.val.1 = 0
    · right; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
    · left; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  rcases cases' with rfl | rfl
  · change y ∈ hodgePiece V.presentation 2 ⟨(2,0),rfl⟩ at hy
    rw [hp, Submodule.mem_span_singleton] at hy
    obtain ⟨r, rfl⟩ := hy
    rw [map_smul, he, smul_zero]
  · have hc : bettiConjugation V.presentation 2 y ∈ hodgePiece V.presentation 2 ⟨(2,0),rfl⟩ :=
      (bettiConjugation_mem_iff V.presentation 2 ⟨(0,2),rfl⟩ y).mp hy
    rw [hp, Submodule.mem_span_singleton] at hc
    obtain ⟨r, hr⟩ := hc
    have hh := congrArg (bettiConjugation V.presentation 2) hr
    rw [map_smulₛₗ, surface_period_conj, bettiConjugation_involutive V.presentation 2 y] at hh
    rw [← hh, map_smul, he', smul_zero]

omit hd
variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

/-- Independence follows from the actual surface Hodge decomposition,
Lefschetz (1,1) and the annihilation of curve classes. -/
theorem period_coeff_independent (M : Marked T 2) (hm : CurveMark M)
    (b : Module.Basis (Fin n) ℚ T) (c : Fin n → ℂ)
    (line : (space M).pureBettiSubspace 2 0 =
      Submodule.span ℂ {surfacePeriod (space M) c (fun k => M.vector (b k))}) :
    LinearIndependent ℚ c := by
  apply Fintype.linearIndependent_iff.mpr
  intro r hr
  obtain ⟨g, hg⟩ := M.vector.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (marking_injective M))
  let f := (b.constr ℚ r).comp g
  have hf (k : Fin n) : f (M.vector (b k)) = r k := by
    have hg' : g (M.vector (b k)) = b k := LinearMap.congr_fun hg _
    simp [f, hg']
  obtain ⟨a, ha⟩ := surface_duality (space M) M.dim f
  have hA := algebraic_of_surface_relation (space M) M.dim c _ line a (by
    simp only [ha, hf]
    exact hr)
  intro k
  have hkill := (hm (M.vector (b k))).mpr ⟨b k, rfl⟩
  have hzero := hkill 1 M.dim.symm a hA
  rw [testQ_swap _ 1 1, ha, hf] at hzero
  exact hzero

def frameOfSurface (M : Marked T 2) (hm : CurveMark M)
    (b : Module.Basis (Fin n) ℚ T) (c : Fin n → ℂ)
    (line : (space M).pureBettiSubspace 2 0 =
      Submodule.span ℂ {surfacePeriod (space M) c (fun k => M.vector (b k))}) :
    PeriodFrame T n := ⟨b, c, period_coeff_independent M hm b c line⟩

end OG10Bridge
