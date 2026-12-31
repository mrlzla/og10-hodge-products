import OrbitSeparation

/-! Isomorphism classes in the two-chart model. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000

variable {t u v r s : ℂ}

theorem orbit_iso_scalar (e : OrbitIso t u v r s) (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : onQuotient t u v) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ g : orbitNegative t u v,
      (e.zero g).val = dx (pencilF t) (C k) * g.val := by
  obtain ⟨k,hk,hm⟩ := section_multiple e ht hu hv h
  refine ⟨k,hk,?_⟩
  intro g
  apply sub_eq_zero.mp
  apply mem_nonZeroDivisors_iff_left.mp (first_regular t u v)
  have he := hom_cross e.zero.toLinearMap (firstSection t u v) g
  change _ * (e.zero g).val = _ * (orbitImageSection e).val at he
  rw [mul_sub,he,hm]
  ring

theorem orbit_iso_parameters (e : OrbitIso t u v r s) (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : onQuotient t u v)
    (hr : r ≠ 0) (h' : onQuotient t r s) : u = r ∧ v = s := by
  obtain ⟨k,hk,he⟩ := orbit_iso_scalar e ht hu hv h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq r (by decide : 0 < 3)
  have hy : onPencil t x s := by rw [cubic_quotient_iff,hx]; exact h'
  have ha (g : orbitNegative t u v) : affinePoint t x s hy g.val = 0 := by
    have hz := ideal_vanish t r s x hy hx (e.zero g)
    rw [he,map_mul,affinePoint_dx,eval_C] at hz
    exact (mul_eq_zero.mp hz).resolve_left hk
  have h₁ := ha (firstSection t u v)
  have h₂ := ha (secondSection t u v)
  change affinePoint t x s hy (dx _ ((X^3-C u)*X^3)) = 0 at h₁
  rw [affinePoint_dx,eval_mul,eval_pow,eval_sub,eval_pow,eval_X,eval_C,hx] at h₁
  change affinePoint t x s hy ((dy _ - dx _ (C v))*dx _ (X^3)) = 0 at h₂
  rw [map_mul,map_sub,affinePoint_dy,affinePoint_dx,eval_C,affinePoint_dx,
    eval_pow,eval_X,hx] at h₂
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hr)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hr)).symm⟩

def identityOrbitIso (t u v : ℂ) : OrbitIso t u v u v where
  zero := LinearEquiv.refl _ _
  inf := LinearEquiv.refl _ _
  glue := fun _ _ _ => Iff.rfl

theorem line_class_fiber {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {p q : OrbitPt} (ht : t ≠ 0)
    (hp : onPencil t p.1 p.2) (hq : onPencil t q.1 q.2)
    (nx : p.1 ≠ 0) (ny : q.1 ≠ 0) (nw : p.2 ≠ 0) :
    Nonempty (OrbitIso t (p.1^3) p.2 (q.1^3) q.2) ↔ q ∈ orbitSupport ζ p := by
  rw [orbitSupport_mem hz nx]
  constructor
  · rintro ⟨e⟩
    obtain ⟨a,b⟩ := orbit_iso_parameters e ht (pow_ne_zero _ nx) nw
      ((cubic_quotient_iff _ _ _).mp hp) (pow_ne_zero _ ny)
      ((cubic_quotient_iff _ _ _).mp hq)
    exact Prod.ext a.symm b.symm
  · intro h
    have a : q.1^3 = p.1^3 := congrArg Prod.fst h
    have b : q.2 = p.2 := by have hb := congrArg Prod.snd h; exact hb
    rw [a,b]
    exact ⟨identityOrbitIso _ _ _⟩

theorem line_class_three {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) {p : OrbitPt}
    (ht : t ≠ 0) (hp : onPencil t p.1 p.2) (nx : p.1 ≠ 0) (nw : p.2 ≠ 0) :
    ∃ f : Fin 3 → OrbitPt, Function.Injective f ∧ ∀ q : OrbitPt,
      (onPencil t q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧
        Nonempty (OrbitIso t (p.1^3) p.2 (q.1^3) q.2)) ↔ q ∈ Set.range f := by
  refine ⟨orbitList ζ p, orbit_injective hz p nx, ?_⟩
  intro q
  change _ ↔ ∃ i, orbitList ζ p i = q
  rw [← orbit_fiber hz _ q nx]
  constructor
  · rintro ⟨hq,ny,_,h⟩
    exact (orbitSupport_mem hz nx q).mp ((line_class_fiber hz ht hp hq nx ny nw).mp h)
  · intro h
    have a : q.1^3 = p.1^3 := congrArg Prod.fst h
    have b : q.2 = p.2 := by have hb := congrArg Prod.snd h; exact hb
    have hq : onPencil t q.1 q.2 := by
      rw [cubic_quotient_iff,a,b]
      exact (cubic_quotient_iff _ _ _).mp hp
    have ny : q.1 ≠ 0 := by intro e; exact pow_ne_zero 3 nx (a.symm.trans (by rw [e]; norm_num))
    exact ⟨hq,ny,b ▸ nw,(line_class_fiber hz ht hp hq nx ny nw).mpr
      ((orbitSupport_mem hz nx q).mpr h)⟩

end OG10Bridge
