import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

noncomputable section
namespace OG10Bridge
open scoped nonZeroDivisors
open Polynomial
set_option maxHeartbeats 1000000

variable {A : Type} [CommRing A]

/-- On a double cover the ideals of the two opposite lifts multiply
to the equation of the fiber, away from inseparability or collision. -/
theorem opposite_product (d y b : A) (unit : IsUnit (2*b))
    (h : d ∣ y^2 - b^2) :
    Ideal.span {d,y-b} * Ideal.span {d,y+b} = Ideal.span {d} := by
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hx with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · rwa [mul_comm, ← sq_sub_sq]
  · let I : Ideal A := Ideal.span {d,y-b}
    let J : Ideal A := Ideal.span {d,y+b}
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have e : d * (2*b) ∈ I * J := by
      rw [show d*(2*b) = d*(y+b) - (y-b)*d by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_mul (Ideal.subset_span (by simp))
        (Ideal.subset_span (by simp))) (Ideal.mul_mem_mul (Ideal.subset_span (by simp))
          (Ideal.subset_span (by simp)))
    obtain ⟨r, hr⟩ := unit.exists_right_inv
    have he := (I*J).mul_mem_right r e
    rwa [mul_assoc, hr, mul_one] at he

/-- Localization is used only to certify the actual ideal as an
invertible module, with no domain or field hypothesis on A. -/
theorem invertible_of_regular_product (I J : Ideal A) (d : A) (hd : d ∈ A⁰)
    (h : I*J = Ideal.span {d}) : Module.Invertible A I := by
  let L := Localization A⁰
  let f := Algebra.ofId A L
  let F := Submodule.mapHom f
  have inj : Function.Injective f.toLinearMap := IsLocalization.injective L (le_refl A⁰)
  have he : F (I*J) = Submodule.spanSingleton A (f d) := by
    rw [h, Submodule.mapHom_apply, Submodule.spanSingleton_apply]
    change Submodule.map f.toLinearMap (Submodule.span A {d}) = _
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hu : IsUnit (f d) := IsLocalization.map_units L (⟨d,hd⟩ : A⁰)
  have hi : IsUnit (F I * F J) := by
    rw [← map_mul, he]
    exact hu.map _
  let U := (isUnit_of_mul_isUnit_left hi).unit
  let e : I ≃ₗ[A] U.val := Submodule.equivMapOfInjective f.toLinearMap inj I
  exact Module.Invertible.congr (M := ↥U.val) e.symm

variable {B : Type} [CommRing B]
abbrev doubleRing (f : B[X]) := QuadraticAlgebra B[X] f 0
abbrev dx (f : B[X]) := algebraMap B[X] (doubleRing f)
abbrev dy (f : B[X]) : doubleRing f := QuadraticAlgebra.omega

theorem dy_square (f : B[X]) : dy f ^ 2 = dx f f := by
  rw [sq, dy, QuadraticAlgebra.omega_mul_omega_eq_add, zero_smul, add_zero,
    Algebra.smul_def, mul_one]

theorem dx_regular (f d : B[X]) (hd : d.Monic) : dx f d ∈ (doubleRing f)⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro z h
  have h₁ := congrArg QuadraticAlgebra.re h
  have h₂ := congrArg QuadraticAlgebra.im h
  apply QuadraticAlgebra.ext
  · apply (mem_nonZeroDivisors_iff_left.mp hd.mem_nonZeroDivisors)
    simpa [dx, QuadraticAlgebra.algebraMap_eq] using h₁
  · apply (mem_nonZeroDivisors_iff_left.mp hd.mem_nonZeroDivisors)
    simpa [dx, QuadraticAlgebra.algebraMap_eq] using h₂

/-- A relative effective Cartier divisor with monic abscissa and a
chosen sheet. The hypotheses permit nonreduced base algebras. -/
structure Sheet (f : B[X]) where
  d : B[X]
  b : B
  monic : d.Monic
  unit : IsUnit (2*b)
  onCurve : d ∣ f - (C b)^2

variable {f : B[X]}
def sheetIdeal (s : Sheet f) : Ideal (doubleRing f) :=
  Ideal.span {dx f s.d, dy f - dx f (C s.b)}

theorem sheet_product (s : Sheet f) :
    sheetIdeal s * Ideal.span {dx f s.d, dy f + dx f (C s.b)} = Ideal.span {dx f s.d} := by
  apply opposite_product
  · simpa only [map_mul,map_ofNat] using (s.unit.map (C : B →+* B[X])).map (dx f)
  · rw [dy_square, ← map_pow, ← map_sub]
    exact map_dvd _ s.onCurve

instance sheetInvertible (s : Sheet f) : Module.Invertible (doubleRing f) (sheetIdeal s) :=
  invertible_of_regular_product _ _ _ (dx_regular f s.d s.monic) (sheet_product s)

/-- The positive divisor line class is the inverse of the ideal class. -/
def sheetPic (s : Sheet f) : CommRing.Pic (doubleRing f) :=
  (CommRing.Pic.mk (doubleRing f) (sheetIdeal s))⁻¹

end OG10Bridge
