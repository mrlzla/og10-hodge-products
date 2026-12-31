import OrbitPicard
import OrbitDivisor

/-! A relative Cartier divisor on the affine chart y²=x¹²+x⁶+t⁶.
The section y=b, d(x)=0 is finite free over the parameter ring. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1000000

variable {B : Type} [CommRing B] {f : B[X]}

def sheetEval (s : Sheet f) : doubleRing f →ₐ[B] AdjoinRoot s.d where
  toFun z := AdjoinRoot.mk s.d (z.re + z.im * C s.b)
  map_one' := by change AdjoinRoot.mk s.d (1+0*C s.b) = 1; simp
  map_zero' := by simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add, map_mul]; ring
  map_mul' x y := by
    have h := AdjoinRoot.mk_eq_zero.mpr s.onCurve
    rw [map_sub, map_pow, sub_eq_zero] at h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_zero, h]
    ring
  commutes' r := by
    change AdjoinRoot.mk s.d (C r + 0 * C s.b) = _
    rw [zero_mul,add_zero,AdjoinRoot.mk_C]
    rfl

theorem sheet_surjective (s : Sheet f) : Function.Surjective (sheetEval s) := by
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  exact ⟨⟨p,0⟩, by change AdjoinRoot.mk s.d (p+0*C s.b) = _; rw [zero_mul, add_zero]⟩

theorem sheet_kernel (s : Sheet f) : sheetIdeal s = RingHom.ker (sheetEval s) := by
  apply le_antisymm
  · rw [sheetIdeal, Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases (show x = dx f s.d ∨ x = dy f - dx f (C s.b) by simpa using hx) with rfl|rfl
    · change AdjoinRoot.mk s.d (s.d + 0*C s.b) = _
      rw [zero_mul, add_zero, AdjoinRoot.mk_self]
    · change AdjoinRoot.mk s.d ((0 - C s.b) + (1-0)*C s.b) = _
      simp
  · intro x hx
    change AdjoinRoot.mk s.d (x.re + x.im * C s.b) = 0 at hx
    obtain ⟨p,hp⟩ := AdjoinRoot.mk_eq_zero.mp hx
    rw [sheetIdeal, Ideal.mem_span_pair]
    refine ⟨dx f p,dx f x.im,?_⟩
    apply QuadraticAlgebra.ext <;> simp [dx,dy,QuadraticAlgebra.algebraMap_eq]
    linear_combination -hp

def sheetQuotient (s : Sheet f) :
    (doubleRing f ⧸ sheetIdeal s) ≃ₐ[B] AdjoinRoot s.d :=
  (Ideal.quotientEquivAlgOfEq B (sheet_kernel s)).trans
    (Ideal.quotientKerAlgEquivOfSurjective (sheet_surjective s))

def sheetBasis (s : Sheet f) :
    Module.Basis (Fin s.d.natDegree) B (doubleRing f ⧸ sheetIdeal s) :=
  (AdjoinRoot.powerBasis' s.monic).basis.map (sheetQuotient s).symm.toLinearEquiv

theorem sheet_length [Nontrivial B] (s : Sheet f) :
    Module.finrank B (doubleRing f ⧸ sheetIdeal s) = s.d.natDegree :=
  (Module.finrank_eq_card_basis (sheetBasis s)).trans (Fintype.card_fin _)

def pencilF (t : B) : B[X] := X^12 + X^6 + C (t^6)

/-- A family of points on the quotient quartic with the two relevant
sheets separated. This works over any commutative parameter ring. -/
structure OrbitBase (B : Type) [CommRing B] where
  t : B
  u : B
  v : B
  eqn : v^2 = u^4 + u^2 + t^6
  away : IsUnit u
  moving : IsUnit (2*v)
  endpoint : IsUnit (2*t^3)

def movingSheet (p : OrbitBase B) : Sheet (pencilF p.t) where
  d := X^3 - C p.u
  b := p.v
  monic := monic_X_pow_sub_C _ (by decide)
  unit := p.moving
  onCurve := by
    refine ⟨X^9 + C p.u * X^6 + (C p.u)^2 * X^3 + (C p.u)^3 + X^3 + C p.u, ?_⟩
    unfold pencilF
    rw [← map_pow, p.eqn, map_add, map_add, map_pow, map_pow, map_pow]
    ring

def fixedSheet (p : OrbitBase B) : Sheet (pencilF p.t) where
  d := X
  b := p.t^3
  monic := monic_X
  unit := p.endpoint
  onCurve := by
    refine ⟨X^11+X^5,?_⟩
    unfold pencilF
    rw [← map_pow, show (p.t^3)^2 = p.t^6 by ring]
    ring

/-- The restriction of O(D+3P) to the affine chart, in mathlib's
Picard group. Both ideals have been proved invertible. -/
def orbitLine (p : OrbitBase B) : CommRing.Pic (doubleRing (pencilF p.t)) :=
  sheetPic (movingSheet p) * sheetPic (fixedSheet p)^3

theorem orbit_relative_degree [Nontrivial B] (p : OrbitBase B) :
    Module.finrank B (doubleRing (pencilF p.t) ⧸ sheetIdeal (movingSheet p)) +
      3 * Module.finrank B (doubleRing (pencilF p.t) ⧸ sheetIdeal (fixedSheet p)) = 6 := by
  rw [sheet_length, sheet_length]
  change (X^3-C p.u).natDegree + 3 * (X : B[X]).natDegree = 6
  rw [natDegree_X_pow_sub_C, natDegree_X]

theorem fixed_translation_cancel (p : OrbitBase B)
    (L M : CommRing.Pic (doubleRing (pencilF p.t))) :
    L * sheetPic (fixedSheet p)^3 = M * sheetPic (fixedSheet p)^3 ↔ L = M :=
  mul_right_cancel_iff

end OG10Bridge
