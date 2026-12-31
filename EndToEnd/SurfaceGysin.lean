import SurfacePeriods

/-! Hodge compatibility of the proper pushforward between two surfaces,
on any finite complex linear combination of rational degree-two classes. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.Cycles.Functoriality
open CategoryTheory.Limits CartesianMonoidalCategory
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open OAI.Analysis.HodgeTheory.Decomposition.Definitions
set_option maxRecDepth 6000
variable {n : ℕ}


theorem three_pieces (V : Variety) :
    V.pureBettiSubspace 2 0 ⊔ (V.pureBettiSubspace 1 1 ⊔ V.pureBettiSubspace 0 2) = ⊤ := by
  apply top_unique
  have ht := (OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration
    V.presentation 2).1.submodule_iSup_eq_top
  rw [← ht]
  apply iSup_le
  intro i
  have cases' : i = ⟨(2,0),rfl⟩ ∨ i = ⟨(1,1),rfl⟩ ∨ i = ⟨(0,2),rfl⟩ := by
    have h := i.property
    by_cases h0 : i.val.1 = 0
    · right; right; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
    by_cases h1 : i.val.1 = 1
    · right; left; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
    · left; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  rcases cases' with rfl | rfl | rfl
  · exact le_of_eq_of_le (IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace V 2 0)
      le_sup_left
  · exact le_of_eq_of_le (IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace V 1 1)
      (le_trans le_sup_left le_sup_right)
  · exact le_of_eq_of_le (IntegralPieces.CM.Abelian.integralPresentation_pureBettiSubspace V 0 2)
      (le_trans le_sup_right le_sup_right)

theorem line_test_linear {W : Type} [AddCommGroup W] [Module ℂ W]
    (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (P Q R : Submodule ℂ W)
    (ht : P ⊔ (Q ⊔ R) = ⊤)
    (hn : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hpq : ∀ v ∈ P, ∀ w ∈ Q, B v w = 0)
    (hpp : ∀ v ∈ P, ∀ w ∈ P, B v w = 0)
    (hqr : ∀ v ∈ Q, ∀ w ∈ R, B v w = 0)
    (hrr : ∀ v ∈ R, ∀ w ∈ R, B v w = 0)
    (x : W) (h : ∀ y ∈ Q ⊔ P, B x y = 0) : x ∈ P := by
  have hr : R ⊔ (Q ⊔ P) = ⊤ := by rw [← ht]; ac_rfl
  refine Pairing.CM.Abelian.mem_diagonal_of_annihilates_offDiagonal
    B P (Q ⊔ R) R (Q ⊔ P) ht hr hn ?_ ?_ x h
  · intro a ha b hb
    obtain ⟨b₁,h₁,b₂,h₂,rfl⟩ := Submodule.mem_sup.mp hb
    rw [map_add, hpq a ha b₁ h₁, hpp a ha b₂ h₂, zero_add]
  · intro a ha b hb
    obtain ⟨a₁,h₁,a₂,h₂,rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.add_apply, hqr a₁ h₁ b hb, hrr a₂ h₂ b hb, zero_add]

theorem zero22 (V : Variety) (p q r s : ℕ) (hp : 2 = p+q) (hr : 2 = r+s)
    (hd : 2+2 = 2*V.complexDimension) (hne : p+r ≠ q+s)
    (a b : V.complexCohomology 2)
    (ha : cast (congrArg (fun d => (V.complexCohomology d : Type)) hp) a ∈ V.pureBettiSubspace p q)
    (hb : cast (congrArg (fun d => (V.complexCohomology d : Type)) hr) b ∈ V.pureBettiSubspace r s) :
    projectiveComplexPairing V 2 2 hd a b = 0 := by
  rw [← projectivePairing_cast_left V 2 hp hd (by omega),
    ← projectivePairing_cast_right V (p+q) hr (by omega) (by omega)]
  exact projectivePairing_zero_of_pure V p q r s _ hne _ _ ha hb

theorem pure20_test (V : Variety) (hd : V.complexDimension = 2)
    (x : V.complexCohomology 2)
    (h : ∀ y ∈ V.pureBettiSubspace 1 1 ⊔ V.pureBettiSubspace 2 0,
      projectiveComplexPairing V 2 2 (by omega) x y = 0) : x ∈ V.pureBettiSubspace 2 0 := by
  have hdim : 2+2 = 2*V.complexDimension := by omega
  refine line_test_linear (W := V.complexCohomology 2)
    (projectiveComplexPairing V 2 2 hdim)
    (V.pureBettiSubspace 2 0) (V.pureBettiSubspace 1 1) (V.pureBettiSubspace 0 2)
    (three_pieces V) (projectiveComplexPairing_left_nondegenerate V 2 2 hdim) ?_ ?_ ?_ ?_ x h
  · exact fun a ha b hb => zero22 V 2 0 1 1 rfl rfl hdim (by decide) a b ha hb
  · exact fun a ha b hb => zero22 V 2 0 2 0 rfl rfl hdim (by decide) a b ha hb
  · exact fun a ha b hb => zero22 V 1 1 0 2 rfl rfl hdim (by decide) a b ha hb
  · exact fun a ha b hb => zero22 V 0 2 0 2 rfl rfl hdim (by decide) a b ha hb

variable {R V : Variety}

theorem surfacePeriod_pull (f : R.toOver ⟶ V.toOver) (c : Fin n → ℂ) (v : Fin n → Even V 1) :
    surfacePeriod R c (fun i => pullQ f 1 (v i)) =
      complexBettiPullback f 2 (surfacePeriod V c v) := by
  unfold surfacePeriod
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (fun z : R.complexCohomology 2 => c i • z)
    (ConcreteCategory.congr_hom (rationalCohomologyInclusion_pullback f 2) (v i))

theorem push_surface_period (f : R.toOver ⟶ V.toOver) (hr : R.complexDimension = 2)
    (hv : V.complexDimension = 2) (c : Fin n → ℂ) (v : Fin n → Even R 1)
    (b : V.complexCohomology 2) :
    projectiveComplexPairing V 2 2 (by omega)
      (surfacePeriod V c (fun i => pushQ f 1 1 (by omega) (v i))) b =
    projectiveComplexPairing R 2 2 (by omega)
      (surfacePeriod R c v) (complexBettiPullback f 2 b) := by
  unfold surfacePeriod
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun z : ℂ => c i • z)
  unfold pushQ
  rw [CyclePushPairing.CM.Abelian.projectivePairing_cohomologyPushforward f
    (map_isProper f) 1 1 2 _ (by omega) (by omega) (by omega),
    projectiveComplexPairing_rational_cap]

theorem surfacePeriod_push_mem (f : R.toOver ⟶ V.toOver) (hr : R.complexDimension = 2)
    (hv : V.complexDimension = 2) (c : Fin n → ℂ) (v : Fin n → Even R 1)
    (h : surfacePeriod R c v ∈ R.pureBettiSubspace 2 0) :
    surfacePeriod V c (fun i => pushQ f 1 1 (by omega) (v i)) ∈ V.pureBettiSubspace 2 0 := by
  apply pure20_test V hv
  intro y hy
  rw [push_surface_period f hr hv]
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, map_add]
  exact (congrArg₂ (· + ·)
    (projectivePairing_zero_of_pure R 2 0 1 1 (by omega) (by decide) _ _ h
      (complexBettiPullback_mem_pureBettiSubspace f 1 1 ha))
    (projectivePairing_zero_of_pure R 2 0 2 0 (by omega) (by decide) _ _ h
      (complexBettiPullback_mem_pureBettiSubspace f 2 0 hb))).trans (zero_add _)

end OG10Bridge
