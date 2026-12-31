import PicardEnds
import Mathlib.Algebra.Polynomial.Laurent

/-! The two ideals glue on the full Laurent overlap, including over
nonreduced parameter rings. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1300000

def quadSubst {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : R) (G r : S) (h : φ F = G * r^2) :
    QuadraticAlgebra R F 0 →+* QuadraticAlgebra S G 0 where
  toFun a := ⟨φ a.re,φ a.im * r⟩
  map_zero' := by ext <;> simp
  map_one' := by
    change (⟨φ 1,φ 0*r⟩ : QuadraticAlgebra S G 0) = ⟨1,0⟩
    rw [map_one,map_zero,zero_mul]
  map_add' x y := by ext <;> simp; ring
  map_mul' x y := by ext <;> simp [h] <;> ring

variable {B : Type} [CommRing B]
abbrev LT (B : Type) [CommRing B] := LaurentPolynomial B
abbrev overlapF (t : B) : LT B := toLaurent (atInfinityF t)
abbrev overlapRing (t : B) := QuadraticAlgebra (LT B) (overlapF t) 0
abbrev lc (t : B) := algebraMap (LT B) (overlapRing t)
abbrev ly (t : B) : overlapRing t := QuadraticAlgebra.omega

def reciprocalMap (B : Type) [CommRing B] : B[X] →+* LT B :=
  LaurentPolynomial.invert.toRingHom.comp toLaurent

theorem reciprocal_X (B : Type) [CommRing B] :
    reciprocalMap B X = LaurentPolynomial.T (-1) := by
  simp [reciprocalMap, LaurentPolynomial.invert_T]

theorem reciprocal_C (a : B) : reciprocalMap B (C a) = LaurentPolynomial.C a := by
  simp [reciprocalMap, LaurentPolynomial.invert_C]

theorem reciprocal_relation (t : B) :
    reciprocalMap B (pencilF t) = overlapF t * LaurentPolynomial.T (-6)^2 := by
  unfold pencilF overlapF atInfinityF
  simp only [map_add, map_one, map_mul, map_pow, reciprocal_C, reciprocal_X, toLaurent_C,
    toLaurent_X, LaurentPolynomial.T_pow, add_mul,one_mul,mul_assoc,← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

def overlapZero (t : B) : doubleRing (pencilF t) →+* overlapRing t :=
  quadSubst (reciprocalMap B) _ _ _ (reciprocal_relation t)

def overlapInf (t : B) : doubleRing (atInfinityF t) →+* overlapRing t :=
  quadSubst toLaurent _ _ 1 (by simp [overlapF])

theorem overlapZero_poly (t : B) (a : B[X]) :
    overlapZero t (dx _ a) = lc t (reciprocalMap B a) := by
  change (⟨reciprocalMap B a,reciprocalMap B 0 * _⟩ : overlapRing t) =
    ⟨reciprocalMap B a,0⟩
  rw [map_zero, zero_mul]

theorem overlapInf_poly (t : B) (a : B[X]) :
    overlapInf t (dx _ a) = lc t (toLaurent a) := by
  change (⟨toLaurent a,toLaurent (0:B[X]) * 1⟩ : overlapRing t) = ⟨toLaurent a,0⟩
  rw [map_zero,zero_mul]

theorem overlapZero_y (t : B) :
    overlapZero t (dy _) = lc t (LaurentPolynomial.T (-6)) * ly t := by
  apply QuadraticAlgebra.ext <;> simp [overlapZero,dy,quadSubst,lc,ly]

theorem overlapInf_y (t : B) : overlapInf t (dy _) = ly t := by
  apply QuadraticAlgebra.ext <;> simp [overlapInf,dy,quadSubst,ly]

theorem end_generator (t u : B) :
    overlapZero t (dx _ (X^3-C u)) =
      lc t (LaurentPolynomial.T (-3)) * overlapInf t (dx _ (endD u)) := by
  rw [overlapZero_poly,overlapInf_poly,← map_mul]
  congr 1
  unfold endD
  simp only [map_sub,map_one,map_mul,map_pow,reciprocal_X,reciprocal_C,toLaurent_X,toLaurent_C,
    LaurentPolynomial.T_pow, mul_sub,mul_one]
  rw [mul_left_comm (LaurentPolynomial.T (-3)), ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

theorem end_sheet (t v : B) :
    overlapZero t (dy _ - dx _ (C v)) =
      lc t (LaurentPolynomial.T (-6)) * overlapInf t (dy _ - dx _ (endB v)) := by
  rw [map_sub,map_sub,overlapZero_y,overlapInf_y,overlapZero_poly,overlapInf_poly,
    mul_sub,← map_mul,reciprocal_C,endB,map_mul toLaurent,toLaurent_C,toLaurent_X_pow,
    mul_left_comm (LaurentPolynomial.T (-6)),← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

theorem scale_span_pair {A : Type} [CommRing A] (x y r s : A)
    (hr : IsUnit r) (hs : IsUnit s) :
    Ideal.span {r*x,s*y} = Ideal.span {x,y} := by
  rw [Ideal.span_insert,Ideal.span_insert x]
  have k (a b : A) (ha : IsUnit a) : Ideal.span {a*b} = Ideal.span {b} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr ha, Ideal.top_mul]
  rw [k _ _ hr,k _ _ hs]

theorem orbit_laurent_gluing (p : OrbitBase B) :
    Ideal.map (overlapZero p.t) (degreeSixIdeal p) =
      Ideal.map (overlapInf p.t) (infinityIdeal p.t p.u p.v) := by
  have he : Ideal.map (overlapZero p.t) (sheetIdeal (fixedSheet p)) = ⊤ := by
    rw [sheetIdeal, Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Ideal.span_insert]
    have hu : IsUnit (overlapZero p.t (dx _ (fixedSheet p).d)) := by
      change IsUnit (overlapZero p.t (dx _ X))
      rw [overlapZero_poly,reciprocal_X]
      exact IsUnit.map _ (LaurentPolynomial.isUnit_T _)
    rw [Ideal.span_singleton_eq_top.mpr hu,top_sup_eq]
  rw [degreeSixIdeal,Ideal.map_mul,Ideal.map_pow,he,← Ideal.one_eq_top,
    one_pow,mul_one,sheetIdeal,infinityIdeal,Ideal.map_span,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton,Set.image_singleton]
  change Ideal.span {overlapZero p.t (dx _ (X^3-C p.u)),
    overlapZero p.t (dy _ - dx _ (C p.v))} = _
  rw [end_generator,end_sheet]
  exact scale_span_pair _ _ _ _ (IsUnit.map _ (LaurentPolynomial.isUnit_T _))
    (IsUnit.map _ (LaurentPolynomial.isUnit_T _))

end OG10Bridge
