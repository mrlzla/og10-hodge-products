import OrbitBaseChange

/-! Exact increments of the positive Cartier line. The proof uses
fractional modules in the total quotient ring and works for repeated
sections and nonreduced base rings. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000

variable {A : Type} [CommRing A]

abbrev LocalLine (A : Type) [CommRing A] := (Submodule A (Localization A⁰))ˣ
abbrev idealImage (A : Type) [CommRing A] :=
  Submodule.mapHom (Algebra.ofId A (Localization A⁰))

theorem image_unit (I J : Ideal A) (d : A) (hd : d ∈ A⁰)
    (h : I*J = Ideal.span {d}) : IsUnit (idealImage A I) := by
  let L := Localization A⁰
  let f := Algebra.ofId A L
  have he : idealImage A (I*J) = Submodule.spanSingleton A (f d) := by
    rw [h, idealImage, Submodule.mapHom_apply, Submodule.spanSingleton_apply]
    change Submodule.map f.toLinearMap (Submodule.span A {d}) = _
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hu : IsUnit (f d) := IsLocalization.map_units L (⟨d,hd⟩ : A⁰)
  apply isUnit_of_mul_isUnit_left (y := idealImage A J)
  rw [← map_mul,he]
  exact hu.map _

theorem image_le_one (I : Ideal A) : idealImage A I ≤ 1 := by
  rw [Submodule.one_eq_range]
  rintro _ ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

theorem scalar_in_image (I : Ideal A) (a : A) :
    algebraMap A (Localization A⁰) a ∈ idealImage A I ↔ a ∈ I := by
  constructor
  · rintro ⟨x,hx,he⟩
    have e : x = a := IsLocalization.injective (Localization A⁰) (le_refl A⁰) he
    rwa [← e]
  · exact fun h => ⟨a,h,rfl⟩

theorem positive_step (U J : LocalLine A) (h : J.val ≤ 1) :
    U.val ≤ (U * J⁻¹).val := by
  have e : U.val = (U*J⁻¹).val * J.val := by
    change U.val = (U*J⁻¹*J).val
    rw [inv_mul_cancel_right]
  exact e.le.trans ((mul_le_mul' le_rfl h).trans (mul_one _).le)

def stepSub (U J : LocalLine A) :=
  Submodule.comap (U*J⁻¹).val.subtype U.val

theorem step_exact (U J : LocalLine A) (h : J.val ≤ 1) :
    Function.Injective (Submodule.inclusion (positive_step U J h)) ∧
    Function.Exact (Submodule.inclusion (positive_step U J h)) (stepSub U J).mkQ ∧
    Function.Surjective (stepSub U J).mkQ := by
  refine ⟨Submodule.inclusion_injective _, ?_, Submodule.mkQ_surjective _⟩
  rw [LinearMap.exact_iff,Submodule.ker_mkQ,Submodule.range_inclusion]
  rfl

/-- Exact scheme-theoretic annihilator, not only its radical. -/
theorem step_annihilator (U J : LocalLine A) (I : Ideal A)
    (he : J.val = idealImage A I) (a : A) :
    (∀ x : (U*J⁻¹).val ⧸ stepSub U J, a • x = 0) ↔ a ∈ I := by
  let V := U * J⁻¹
  have hv : V.val * J.val = U.val := by
    change (U*J⁻¹*J).val = U.val
    rw [inv_mul_cancel_right]
  rw [← scalar_in_image, ← he]
  constructor
  · intro h
    let m := algebraMap A (Localization A⁰) a
    have hh : ∀ x ∈ V.val, m*x ∈ U.val := by
      intro x hx
      have hy := h ((stepSub U J).mkQ ⟨x,hx⟩)
      rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
      change a • x ∈ U.val at hy
      rw [Algebra.smul_def] at hy
      exact hy
    have hle : Submodule.spanSingleton A m * V.val ≤ U.val := by
      apply Submodule.mul_le.mpr
      intro y hy x hx
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_mul_assoc]
      exact U.val.smul_mem r (hh x hx)
    have hle' : Submodule.spanSingleton A m ≤ J.val := by
      have h' := mul_le_mul' hle (le_refl V⁻¹.val)
      rw [mul_assoc,show V.val * V⁻¹.val = 1 from V.mul_inv,mul_one,← hv,
        mul_comm V.val, mul_assoc, show V.val * V⁻¹.val = 1 from V.mul_inv,mul_one] at h'
      exact h'
    exact hle' (Submodule.subset_span (Set.mem_singleton m))
  · intro ha x
    obtain ⟨y,rfl⟩ := (stepSub U J).mkQ_surjective x
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change a • y.val ∈ U.val
    rw [Algebra.smul_def,← hv,mul_comm (algebraMap A (Localization A⁰) a)]
    exact Submodule.mul_mem_mul y.property ha

variable {B : Type} [CommRing B] {f : B[X]}

def idealUnit (s : Sheet f) : LocalLine (doubleRing f) :=
  (image_unit _ _ _ (dx_regular f s.d s.monic) (sheet_product s)).unit

theorem sheetPic_eq (s : Sheet f) :
    sheetPic s = Submodule.unitsToPic (doubleRing f) (Localization (doubleRing f)⁰) (idealUnit s)⁻¹ := by
  rw [map_inv,sheetPic]
  apply congrArg Inv.inv
  apply CommRing.Pic.mk_eq_mk_iff.mpr
  let L := Localization (doubleRing f)⁰
  let i := Algebra.ofId (doubleRing f) L
  have hi : Function.Injective i.toLinearMap :=
    IsLocalization.injective L (le_refl (doubleRing f)⁰)
  exact ⟨Submodule.equivMapOfInjective i.toLinearMap hi _⟩

end OG10Bridge
