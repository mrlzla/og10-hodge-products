import SurfaceAction
import OrbitMultiplier

/-! A realized rational map of marked spaces that is bijective is
period-compatible if the target has a one-dimensional holomorphic
two-form space and the source has a spanning period frame. -/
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
variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

def formSum (A : Marked T 2) {k : ℕ} (c : Fin k → ℂ) (v : Fin k → T) :
    (space A).complexCohomology 2 :=
  surfacePeriod (space A) c (fun i => A.vector (v i))

theorem formSum_eq (A : Marked T 2) {k : ℕ} (c : Fin k → ℂ) (v : Fin k → T) :
    formSum A c v = complexMark A (∑ i, c i ⊗ₜ[ℚ] v i) := by
  rw [map_sum]
  simp only [complexMark_tmul]
  rfl

theorem formSum_transport (A F : Marked T 2) (f : OG10.Operator T)
    {k l : ℕ} (c : Fin k → ℂ) (v : Fin k → T) (d : Fin l → ℂ) (w : Fin l → T) (a : ℂ) :
    (a • formSum A c v = formSum A d w) ↔
      a • formSum F c (fun i => f (v i)) = formSum F d (fun i => f (w i)) := by
  rw [formSum_eq, formSum_eq, formSum_eq, formSum_eq,
    ← map_smul, ← map_smul, (complexMark_injective A).eq_iff,
    (complexMark_injective F).eq_iff,
    ← (LinearEquiv.baseChange ℚ ℂ T T f).injective.eq_iff]
  simp only [map_smul, map_sum, LinearEquiv.baseChange_tmul]

theorem realized_period_forward {A F : Marked T 2} {f : OG10.Operator T}
    (h : Realized A F f) {k : ℕ} (c : Fin k → ℂ) (v : Fin k → T)
    (hp : periodTest A k c v) :
    periodTest F k c (fun i => f (v i)) := by
  obtain ⟨z,hz⟩ := h
  have he := algebraic_kernel_preserves_period (A := space A) F.dim
    (kernelClass _ _ z) ⟨z,rfl⟩ c (fun i => A.vector (v i)) hp
  simp only [markedVector] at hz
  simp only [hz] at he
  exact he

theorem frame_nonzero [Nontrivial T] (A : Marked T 2) (P : PeriodFrame T n) :
    periodValue P (space A) A.vector ≠ 0 := by
  intro h
  have h0 : periodValue P (space A) (0 : T →ₗ[ℚ] Even (space A) 1) = 0 := by
    simp [periodValue]
  have e := period_detects P (space A) A.vector 0 (h.trans h0.symm)
  obtain ⟨x,hx⟩ := exists_ne (0 : T)
  exact hx (marking_injective A (by rw [e]; rfl))

theorem realized_period_iff [Nontrivial T] (A F : Marked T 2)
    (P : PeriodFrame T n) (ha : HasPeriod P A)
    (hf : Module.finrank ℂ ((space F).pureBettiSubspace 2 0) = 1)
    (f : OG10.Operator T) (h : Realized A F f) :
    PeriodCompatible A F f := by
  have hm : periodTest A n P.coeff P.basis := by
    change periodValue P (space A) A.vector ∈ (space A).pureBettiSubspace 2 0
    rw [ha]
    exact Submodule.subset_span (Set.mem_singleton _)
  let ω := formSum F P.coeff (fun i => f (P.basis i))
  have mem : ω ∈ (space F).pureBettiSubspace 2 0 := realized_period_forward h _ _ hm
  have ne : ω ≠ 0 := by
    intro he
    have eq := (formSum_transport A F f P.coeff P.basis P.coeff P.basis 0).mpr
      (show (0:ℂ) • ω = ω from (zero_smul _ _).trans he.symm)
    exact frame_nonzero A P (eq.symm.trans (zero_smul _ _))
  let v₀ : (space F).pureBettiSubspace 2 0 := ⟨ω,mem⟩
  have hn : v₀ ≠ 0 := fun e => ne (congrArg Subtype.val e)
  intro k c v
  refine ⟨realized_period_forward h c v, ?_⟩
  intro hmem
  obtain ⟨a,he⟩ := (finrank_eq_one_iff_of_nonzero' v₀ hn).mp hf
    ⟨formSum F c (fun i => f (v i)), hmem⟩
  change formSum A c v ∈ (space A).pureBettiSubspace 2 0
  rw [ha, Submodule.mem_span_singleton]
  exact ⟨a, (formSum_transport A F f P.coeff P.basis c v a).mpr (congrArg Subtype.val he)⟩

end OG10Bridge
