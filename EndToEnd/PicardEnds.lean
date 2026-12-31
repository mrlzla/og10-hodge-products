import OrbitBaseChange
import PencilSections

/-! The other chart and the overlap equations for the ideal of D+3P.
Use the negative divisor throughout. Dualization is reversible. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000

variable {B : Type} [CommRing B]
def atInfinityF (t : B) : B[X] := 1 + X^6 + C (t^6)*X^12
def endD (u : B) : B[X] := 1 - C u * X^3
def endB (v : B) : B[X] := C v * X^6

def infinityIdeal (t u v : B) : Ideal (doubleRing (atInfinityF t)) :=
  Ideal.span {dx _ (endD u), dy _ - dx _ (endB v)}

theorem regular_constant_one (p : B[X]) (h : p.eval 0 = 1) : p ∈ B[X]⁰ := by
  apply Polynomial.mem_nonZeroDivisors_iff.mpr
  intro r he
  have hh := congrArg (eval (0:B)) he
  simpa [Polynomial.smul_eq_C_mul, h] using hh

theorem end_regular (t u : B) : dx (atInfinityF t) (endD u) ∈ (doubleRing (atInfinityF t))⁰ := by
  have hd := regular_constant_one (endD u) (by simp [endD])
  rw [mem_nonZeroDivisors_iff_left]
  intro z h
  have h₁ := congrArg QuadraticAlgebra.re h
  have h₂ := congrArg QuadraticAlgebra.im h
  apply QuadraticAlgebra.ext <;> apply (mem_nonZeroDivisors_iff_left.mp hd)
  · simpa [dx, QuadraticAlgebra.algebraMap_eq] using h₁
  · simpa [dx, QuadraticAlgebra.algebraMap_eq] using h₂

theorem end_coprime (u v : B) (hv : IsUnit (2*v)) : IsCoprime (endD u) (2 * endB v) := by
  obtain ⟨r, hr⟩ := hv.exists_right_inv
  refine ⟨1+C u*X^3,C u^2*C r,?_⟩
  have hc : 2 * C v * C r = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (C : B →+* B[X]) hr
  unfold endD endB
  linear_combination C u ^ 2 * X ^ 6 * hc

theorem end_curve (p : OrbitBase B) : endD p.u ∣ atInfinityF p.t - endB p.v ^ 2 := by
  refine ⟨1 + C p.u * X^3 + (C p.u^2+1)*X^6 + (C p.u^3+C p.u)*X^9,?_⟩
  unfold atInfinityF endB endD
  rw [mul_pow, ← map_pow, p.eqn, map_add, map_add]
  simp only [map_pow]
  ring

theorem bezout_product {A : Type} [CommRing A] (d y b : A) (co : IsCoprime d (2*b))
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
    obtain ⟨r,s,he⟩ := co
    have hdd : d*d ∈ I*J :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hc : d = r*(d*d) + s*(d*(2*b)) := by linear_combination -d*he
    change d ∈ I*J
    rw [hc]
    exact (I*J).add_mem ((I*J).mul_mem_left _ hdd) ((I*J).mul_mem_left _ e)

theorem infinity_invertible (p : OrbitBase B) :
    Module.Invertible (doubleRing (atInfinityF p.t)) (infinityIdeal p.t p.u p.v) := by
  let g := atInfinityF p.t
  apply invertible_of_regular_product _ (Ideal.span {dx g (endD p.u),dy g + dx g (endB p.v)})
    _ (end_regular p.t p.u)
  apply bezout_product
  · simpa only [map_mul,map_ofNat] using (end_coprime _ _ p.moving).map (dx g)
  · rw [dy_square, ← map_pow, ← map_sub]
    exact map_dvd _ (end_curve p)

/-- On xz=1 use w=z⁶y. A weight m pair agrees on the overlap after
the transition z^m. Comparing coefficients avoids a choice of square root. -/
def OnOverlap (t : ℂ) (m : ℕ) (a : doubleRing (pencilF t)) (b : doubleRing (atInfinityF t)) : Prop :=
  ∀ z : ℂ, z ≠ 0 →
    z^m * a.re.eval z⁻¹ = b.re.eval z ∧ z^m * a.im.eval z⁻¹ = z^6 * b.im.eval z

def orbitNegative (t u v : ℂ) : Ideal (doubleRing (pencilF t)) :=
  Ideal.span {dx _ (X^3 - C u),dy _ - dx _ (C v)} *
    Ideal.span {dx _ X,dy _ - dx _ (C (t^3))} ^ 3

theorem orbitNegative_eq (p : OrbitBase ℂ) :
    orbitNegative p.t p.u p.v = degreeSixIdeal p := rfl

theorem overlap_curve (t z : ℂ) (hz : z ≠ 0) :
    z^12 * (pencilF t).eval z⁻¹ = (atInfinityF t).eval z := by
  simp [pencilF,atInfinityF]
  field_simp

theorem overlap_first (t u : ℂ) :
    OnOverlap t 6 (dx _ ((X^3 - C u)*X^3)) (dx _ (endD u)) := by
  intro z hz
  change z^6 * eval z⁻¹ ((X^3-C u)*X^3) = eval z (endD u) ∧ z^6 * eval z⁻¹ 0 = z^6 * eval z 0
  simp [endD]
  field_simp

theorem overlap_second (t v : ℂ) :
    OnOverlap t 9 ((dy _ - dx _ (C v)) * dx _ (X^3)) (dy _ - dx _ (endB v)) := by
  intro z hz
  simp only [dx, dy, QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega]
  simp [endB]
  field_simp
  exact ⟨trivial,trivial⟩

end OG10Bridge
