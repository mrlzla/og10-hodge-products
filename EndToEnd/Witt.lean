import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic

/-! Witt extension for a nondegenerate source. The ambient form may be degenerate. -/
namespace OG10.Witt
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (B : LinearMap.BilinForm ℚ V)

def mirror (z v : V) : V := v - (2 * B z v / B z z) • z

theorem twice (z : V) (hz : B z z ≠ 0) (v : V) :
    mirror B z (mirror B z v) = v := by
  have e : B z (mirror B z v) = - B z v := by
    simp only [mirror, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  unfold mirror at e ⊢
  rw [e, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

def reflect (z : V) (hz : B z z ≠ 0) : V ≃ₗ[ℚ] V where
  toFun := mirror B z
  invFun := mirror B z
  left_inv := twice B z hz
  right_inv := twice B z hz
  map_add' v w := by
    simp only [mirror, map_add, mul_add, add_div, add_smul]
    abel
  map_smul' c v := by
    simp only [mirror, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem isometry (sym : B.IsSymm) (z : V) (hz : B z z ≠ 0) (u v : V) :
    B (reflect B z hz u) (reflect B z hz v) = B u v := by
  change B (mirror B z u) (mirror B z v) = B u v
  simp only [mirror, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [sym.eq u z]
  field_simp
  ring

theorem fixed (z : V) (hz : B z z ≠ 0) (v : V) (hv : B z v = 0) :
    reflect B z hz v = v := by
  change mirror B z v = v
  simp [mirror,hv]

theorem send_diff (sym : B.IsSymm) (x y : V) (h : B x x = B y y)
    (hne : B (x-y) (x-y) ≠ 0) : reflect B (x-y) hne x = y := by
  have h1 : 2*B (x-y) x / B (x-y) (x-y) = 1 := by
    apply (div_eq_one_iff_eq hne).mpr
    simp only [map_sub,LinearMap.sub_apply]
    rw [sym.eq y x, h]
    ring
  change mirror B (x-y) x = y
  rw [mirror,h1,one_smul,sub_sub_cancel]

theorem send (sym : B.IsSymm) (x y : V) (h : B x x = B y y) (hy : B y y ≠ 0) :
    ∃ R : V ≃ₗ[ℚ] V, (∀ v w, B (R v) (R w) = B v w) ∧ R x = y ∧
      ∀ v, B x v = 0 → B y v = 0 → R v = v := by
  by_cases hn : B (x-y) (x-y) ≠ 0
  · refine ⟨reflect B _ hn, isometry B sym _ hn, send_diff B sym _ _ h hn, ?_⟩
    exact fun v a b => fixed B _ hn v (by simp [a,b])
  · have hm : B (x - -y) (x - -y) ≠ 0 := by
      push Not at hn
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply] at hn ⊢
      intro contra
      apply hy
      linarith
    refine ⟨(reflect B _ hm).trans (reflect B y hy),?_,?_,?_⟩
    · intro v w
      simp only [LinearEquiv.trans_apply, isometry B sym]
    · rw [LinearEquiv.trans_apply,send_diff B sym x (-y) (by simp [h]) hm, map_neg]
      change -mirror B y y = y
      have h2 : (2:ℚ)*B y y/B y y = 2 := mul_div_cancel_right₀ _ hy
      rw [mirror,h2,two_smul]
      abel
    · intro v a b
      rw [LinearEquiv.trans_apply, fixed B _ hm v (by simp [a,b]),fixed B _ hy v b]

theorem extend_list (sym : B.IsSymm) {ι : Type*} (x y : ι → V)
    (eq : ∀ i j, B (x i) (x j) = B (y i) (y j))
    (ort : ∀ i j, i ≠ j → B (y i) (y j) = 0)
    (ne : ∀ i, B (y i) (y i) ≠ 0) (s : Finset ι) :
    ∃ R : V ≃ₗ[ℚ] V, (∀ v w, B (R v) (R w) = B v w) ∧
      ∀ i ∈ s, R (x i) = y i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearEquiv.refl ℚ V,fun _ _ => rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A,hA,hx⟩ := ih
    obtain ⟨C,hC,he,hf⟩ := send B sym (A (x i)) (y i)
      ((hA _ _).trans (eq i i)) (ne i)
    refine ⟨A.trans C, fun v w => (hC _ _).trans (hA v w), ?_⟩
    intro j hj
    rw [LinearEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hs
    · exact he
    · have h0 := ort i j (fun h => hi (h.symm ▸ hs))
      rw [hx j hs]
      exact hf _ (by rw [← hx j hs,hA,eq]; exact h0) h0

theorem extend {T : Type*} [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
    (sym : B.IsSymm) (q : LinearMap.BilinForm ℚ T) (qs : q.IsSymm) (qn : q.Nondegenerate)
    (i j : T →ₗ[ℚ] V)
    (hi : ∀ x y, B (i x) (i y) = q x y) (hj : ∀ x y, B (j x) (j y) = q x y) :
    ∃ R : V ≃ₗ[ℚ] V, (∀ v w, B (R v) (R w) = B v w) ∧
      ∀ t, R (i t) = j t := by
  classical
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp qs)
  have ho : ∀ i j, i ≠ j → q (b i) (b j) = 0 := hb
  obtain ⟨R,hR,eq⟩ := extend_list B sym (fun x => i (b x)) (fun x => j (b x))
    (fun x y => (hi _ _).trans (hj _ _).symm)
    (fun x y h => (hj _ _).trans (ho x y h))
    (fun x => by rw [hj]; exact hb.not_isOrtho_basis_self_of_separatingLeft qn.1 x)
    Finset.univ
  have e : R.toLinearMap.comp i = j := b.ext (fun x => eq x (Finset.mem_univ _))
  exact ⟨R,hR,fun t => DFunLike.congr_fun e t⟩
end
end OG10.Witt
