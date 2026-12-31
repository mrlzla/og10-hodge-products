import TheoremOne

/-! Compare rational maps using one complex period. The basis hypothesis is
explicit and no rationality of the period coordinates is asserted. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.Cycles.Functoriality
open CategoryTheory.Limits CartesianMonoidalCategory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicTopology.Cohomology.Singular

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n i j : ℕ}

structure PeriodFrame (T : Type) [AddCommGroup T] [Module ℚ T] (n : ℕ) where
  basis : Module.Basis (Fin n) ℚ T
  coeff : Fin n → ℂ
  independent : LinearIndependent ℚ coeff

def periodValue (P : PeriodFrame T n) (Y : Variety) (f : T →ₗ[ℚ] Even Y 1) :
    Y.complexCohomology 2 :=
  ∑ k, P.coeff k • (show Y.complexCohomology 2 from
    Y.rationalCohomologyInclusion 2 (f (P.basis k)))

/-- Evaluate on arbitrary rational homology. Independence separates the
coefficients and universal coefficients separate the rational classes. -/
theorem period_detects (P : PeriodFrame T n) (Y : Variety) (f g : T →ₗ[ℚ] Even Y 1)
    (h : periodValue P Y f = periodValue P Y g) : f = g := by
  let Z := Betti.Scheme.schemePointSpace Y.toOver
  apply P.basis.ext
  intro k
  apply (UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) Z 2).injective
  apply LinearMap.ext
  intro z
  have he := congrArg (fun u => evaluateComplexOnRationalHomology Z 2 u z) h
  have formula (v : T →ₗ[ℚ] Even Y 1) :
      evaluateComplexOnRationalHomology Z 2 (periodValue P Y v) z =
        ∑ t, Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) Z 2 (v (P.basis t)) z • P.coeff t := by
    unfold periodValue
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro t _
    exact evaluateComplexOnRationalHomology_smul_rational Z 2 (P.coeff t) (v (P.basis t)) z
  change evaluateComplexOnRationalHomology Z 2 (periodValue P Y f) z =
    evaluateComplexOnRationalHomology Z 2 (periodValue P Y g) z at he
  rw [formula, formula] at he
  exact Fintype.linearIndependent_iffₛ.mp P.independent _ _ he k

def HasPeriod (P : PeriodFrame T n) (M : Marked T i) : Prop :=
  (space M).pureBettiSubspace 2 0 =
    Submodule.span ℂ {periodValue P (space M) M.vector}

theorem marking_injective (M : Marked T i) : Function.Injective M.vector := by
  obtain ⟨B, e, _, he⟩ := M.marking
  intro u v h
  apply e.injective
  apply Subtype.ext
  exact (he u).symm.trans ((congrArg (betti M.S 1) h).trans (he v))

def complexMark (M : Marked T i) : ℂ ⊗[ℚ] T →ₗ[ℂ] (space M).complexCohomology 2 :=
  (singularCohomologyComplexification (Betti.Scheme.schemePointSpace (space M).toOver) 2).comp
    (M.vector.baseChange ℂ)

theorem complexMark_injective (M : Marked T i) : Function.Injective (complexMark M) := by
  let : FiniteDimensional ℚ ((space M).rationalCohomology 2) :=
    OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite
      (space M) 2
  apply (singularCohomologyComplexification_injective
    (Betti.Scheme.schemePointSpace (space M).toOver) 2).comp
  exact TensorProduct.map_injective_of_flat_flat (LinearMap.id : ℂ →ₗ[ℚ] ℂ)
    M.vector Function.injective_id (marking_injective M)

theorem complexMark_tmul (M : Marked T i) (a : ℂ) (v : T) :
    complexMark M (a ⊗ₜ[ℚ] v) = a • complexVector M v := by
  unfold complexMark
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
  rfl

theorem periodTest_tensor (P : PeriodFrame T n) (M : Marked T i)
    (h : HasPeriod P M) (l : ℕ) (c : Fin l → ℂ) (v : Fin l → T) :
    periodTest M l c v ↔ ∃ z : ℂ,
      z • (∑ k, P.coeff k ⊗ₜ[ℚ] P.basis k) = ∑ k, c k ⊗ₜ[ℚ] v k := by
  unfold periodTest
  rw [h, Submodule.mem_span_singleton]
  apply exists_congr
  intro z
  rw [← (complexMark_injective M).eq_iff, map_smul, map_sum, map_sum]
  simp only [complexMark_tmul]
  rfl

theorem common_period (P : PeriodFrame T n) {M : Marked T i} {N : Marked T j}
    (hm : HasPeriod P M) (hn : HasPeriod P N) :
    PeriodCompatible M N (LinearEquiv.refl ℚ T) := by
  intro l c v
  exact (periodTest_tensor P M hm l c v).trans (periodTest_tensor P N hn l c v).symm

end OG10Bridge
