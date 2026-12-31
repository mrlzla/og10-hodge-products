import OrbitOverlap
import OrbitFibers

/-! Relate the pointwise transition to the actual Laurent algebra.
An isomorphism which commutes with the two restriction maps preserves
all weighted section pairs. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1300000

abbrev evalLaurent (z : ℂˣ) := LaurentPolynomial.eval₂ (RingHom.id ℂ) z

theorem eval_reciprocal (z : ℂˣ) (a : ℂ[X]) :
    evalLaurent z (reciprocalMap ℂ a) = a.eval (↑(z⁻¹)) := by
  have he : (evalLaurent z).comp (reciprocalMap ℂ) = evalRingHom (↑(z⁻¹) : ℂ) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [evalLaurent,reciprocal_C]
    · simp [evalLaurent,reciprocal_X]
  exact DFunLike.congr_fun he a

theorem eval_Laurent_X (z : ℂˣ) (a : ℂ[X]) :
    evalLaurent z (toLaurent a) = a.eval (z:ℂ) := by
  rw [evalLaurent,LaurentPolynomial.eval₂_toLaurent,eval₂_id]

theorem laurent_ext (p q : LT ℂ) (h : ∀ z, evalLaurent z p = evalLaurent z q) : p = q := by
  obtain ⟨m,f,hf⟩ := LaurentPolynomial.exists_T_pow (p-q)
  have he : f = 0 := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro z hz
    let u : ℂˣ := Units.mk0 z hz
    change eval (u:ℂ) f = eval (u:ℂ) 0
    rw [← eval_Laurent_X u f, hf, map_mul, map_sub, h u, sub_self, zero_mul, eval_zero]
  have hh : (p-q)*LaurentPolynomial.T m = 0*LaurentPolynomial.T m := by
    rw [← hf, he, map_zero,zero_mul]
  exact sub_eq_zero.mp ((LaurentPolynomial.isUnit_T (R := ℂ) m).mul_right_cancel hh)

theorem weighted_overlap (t : ℂ) (m : ℕ) (a : affineRing t) (b : infinityRing t) :
    OnOverlap t m a b ↔ lc t (LaurentPolynomial.T m) * overlapZero t a = overlapInf t b := by
  let k := LaurentPolynomial.T (R := ℂ)
  have hr : (lc t (k m) * overlapZero t a).re = k m * reciprocalMap ℂ a.re := by
    simp [lc, overlapZero, quadSubst]
  have hi : (lc t (k m) * overlapZero t a).im =
      k m * (reciprocalMap ℂ a.im * k (-6)) := by
    simp [lc, overlapZero, quadSubst,k]
  have hb : (overlapInf t b).im = toLaurent b.im := by simp [overlapInf,quadSubst]
  have hk (z : ℂˣ) (l : ℕ) : evalLaurent z (k l) = (z:ℂ)^l :=
    LaurentPolynomial.eval₂_T_n _ _ _
  have hn (z : ℂˣ) : evalLaurent z (k (-6)) = ((z:ℂ)⁻¹)^6 := by
    simp [k,evalLaurent]
  rw [QuadraticAlgebra.ext_iff,hr,hi,hb]
  change OnOverlap t m a b ↔ k m * reciprocalMap ℂ a.re = toLaurent b.re ∧
    k m * (reciprocalMap ℂ a.im * k (-6)) = toLaurent b.im
  constructor
  · intro h
    constructor
    · apply laurent_ext
      intro z
      rw [map_mul,hk,eval_reciprocal,eval_Laurent_X]
      simpa using (h z z.ne_zero).1
    · apply laurent_ext
      intro z
      rw [map_mul,hk,map_mul,eval_reciprocal,hn,eval_Laurent_X,← mul_assoc,inv_pow]
      have he := (h z z.ne_zero).2
      rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ z.ne_zero), mul_comm (eval _ b.im)]
      simpa using he
  · rintro ⟨h₁,h₂⟩ z hz
    let u := Units.mk0 z hz
    have e₁ := congrArg (evalLaurent u) h₁
    have e₂ := congrArg (evalLaurent u) h₂
    rw [map_mul,hk,eval_reciprocal,eval_Laurent_X] at e₁
    rw [map_mul,hk,map_mul,eval_reciprocal,hn,eval_Laurent_X,← mul_assoc,inv_pow,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ u.ne_zero),mul_comm (eval _ b.im)] at e₂
    exact ⟨e₁,e₂⟩

end OG10Bridge
