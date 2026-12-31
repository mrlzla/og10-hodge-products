import PicardEnds

/-! The two generators used for testing a homomorphism of the negative
degree-six ideals. Their behavior at the conjugate points controls
poles which cannot be detected from affine Picard classes alone. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000

abbrev affineRing (t : ℂ) := doubleRing (pencilF t)
abbrev infinityRing (t : ℂ) := doubleRing (atInfinityF t)

variable (t u v : ℂ)

def affinePoint (x w : ℂ) (h : onPencil t x w) : affineRing t →+* ℂ where
  toFun z := z.re.eval x + z.im.eval x * w
  map_zero' := by simp
  map_one' := by change eval x 1 + eval x 0 * w = 1; simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    have he : (pencilF t).eval x = w^2 := by simpa [pencilF] using h.symm
    simp [he]
    ring

theorem affinePoint_dx (x w : ℂ) (h : onPencil t x w) (a : ℂ[X]) :
    affinePoint t x w h (dx _ a) = a.eval x := by
  change eval x a + eval x 0 * w = _
  simp

theorem affinePoint_dy (x w : ℂ) (h : onPencil t x w) :
    affinePoint t x w h (dy _) = w := by
  change eval x 0 + eval x 1 * w = _
  simp

def firstSection (t u v : ℂ) : orbitNegative t u v :=
  ⟨dx _ ((X^3-C u)*X^3),by
    rw [map_mul,map_pow]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp))
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 3)⟩

def secondSection (t u v : ℂ) : orbitNegative t u v :=
  ⟨(dy _ - dx _ (C v))*dx _ (X^3),by
    rw [map_pow]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp))
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 3)⟩

def thirdSection (t u v : ℂ) : orbitNegative t u v :=
  ⟨dx _ (X^3-C u)*(dy _ - dx _ (C (t^3)))^3,by
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp))
      (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 3)⟩

theorem first_regular : (firstSection t u v).val ∈ (affineRing t)⁰ :=
  dx_regular _ _ ((monic_X_pow_sub_C _ (by decide : 3 ≠ 0)).mul (monic_X.pow 3))

theorem first_nonzero : (firstSection t u v).val ≠ 0 :=
  nonZeroDivisors.ne_zero (first_regular t u v)

theorem ideal_vanish (x : ℂ) (h : onPencil t x v) (hx : x^3 = u)
    (a : orbitNegative t u v) : affinePoint t x v h a.val = 0 := by
  have ha : a.val ∈ Ideal.span {dx (pencilF t) (X^3-C u), dy _ - dx _ (C v)} :=
    Ideal.mul_le_left a.property
  obtain ⟨r,s,e⟩ := Ideal.mem_span_pair.mp ha
  rw [← e]
  simp [map_add, map_sub, map_mul, affinePoint_dx, affinePoint_dy,hx]

/-- At the fixed point, y−t³ vanishes modulo x³. -/
theorem thick_point (ht : t ≠ 0) (a : orbitNegative t u v) :
    X^3 ∣ a.val.re + a.val.im * C (t^3) := by
  let s : Sheet (pencilF t) := {
    d := X^3
    b := t^3
    monic := monic_X.pow 3
    unit := isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
    onCurve := by
      refine ⟨X^9+X^3,?_⟩
      unfold pencilF
      rw [← map_pow, show (t^3)^2 = t^6 by ring]
      ring }
  let I : Ideal (affineRing t) := Ideal.span {dx _ X,dy _ - dx _ (C (t^3))}
  let r := sheetEval s
  have hk : r (dy _ - dx _ (C (t^3))) = 0 := by
    apply RingHom.mem_ker.mp
    rw [← sheet_kernel]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : (r (dx _ X))^3 = 0 := by
    rw [← map_pow, ← map_pow]
    apply RingHom.mem_ker.mp
    rw [← sheet_kernel]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have he : I.map r = Ideal.span {r (dx _ X)} := by
    rw [show I = _ from rfl, Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hk]
    simp
  have ha : a.val ∈ I^3 := Ideal.mul_le_right a.property
  have hmem := Ideal.mem_map_of_mem r ha
  rw [Ideal.map_pow,he,Ideal.span_singleton_pow,hd,Ideal.mem_span_singleton,zero_dvd_iff] at hmem
  exact AdjoinRoot.mk_eq_zero.mp (show r a.val = 0 from hmem)

theorem hom_cross {R : Type} [CommRing R] {I J : Ideal R} (f : I →ₗ[R] J)
    (x y : I) : x.val * (f y).val = y.val * (f x).val := by
  have e : x.val • y = y.val • x := Subtype.ext (mul_comm x.val y.val)
  have h := congrArg f e
  rw [map_smul,map_smul] at h
  exact congrArg Subtype.val h

end OG10Bridge
