import OrbitDivisor
import Mathlib.Algebra.Polynomial.Reverse

/-! A two-chart rigidity test for the moving divisor. In the function
(a(x)+v b(x))/(x³-u), numerator coefficients regular at infinity
after multiplication by z³ are c(z) and d(z) for z=1/x, w=z⁶v. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 800000

def RegularAtEnds (a b : ℂ[X]) : Prop :=
  ∃ c d : ℂ[X], ∀ z : ℂ, z ≠ 0 →
    z^3 * a.eval z⁻¹ = c.eval z ∧ b.eval z⁻¹ = z^3 * d.eval z

theorem reverse_value (a : ℂ[X]) (z : ℂ) (hz : z ≠ 0) :
    a.reverse.eval z = z^a.natDegree * a.eval z⁻¹ := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ a
  rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, inv_pow] at he
  rw [← he]
  field_simp

theorem no_negative_degree (a c : ℂ[X]) (r s : ℕ) (h : r < s + a.natDegree)
    (e : ∀ z : ℂ, z ≠ 0 → z^r * a.eval z⁻¹ = z^s * c.eval z) : a = 0 := by
  let l := s + a.natDegree - r
  have hl : 0 < l := by unfold l; omega
  have eq : a.reverse = X^l * c := by
    apply eq_of_infinite_eval_eq
    refine (Set.finite_singleton (0:ℂ)).infinite_compl.mono ?_
    intro z hz
    have nz : z ≠ 0 := hz
    change a.reverse.eval z = (X^l*c).eval z
    rw [reverse_value _ _ nz, eval_mul, eval_pow, eval_X]
    apply mul_left_cancel₀ (pow_ne_zero r nz)
    calc
      _ = z^a.natDegree * (z^r * a.eval z⁻¹) := by ring
      _ = z^a.natDegree * (z^s * c.eval z) := by rw [e z nz]
      _ = z^(s+a.natDegree) * c.eval z := by rw [pow_add]; ring
      _ = z^r * (z^l * c.eval z) := by rw [← mul_assoc, ← pow_add, show r+l = s+a.natDegree by unfold l; omega]
  have h0 := congrArg (eval (0:ℂ)) eq
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, eval_mul, eval_pow, eval_X,
    zero_pow hl.ne', zero_mul] at h0
  exact leadingCoeff_eq_zero.mp h0

theorem numerator_bound (a b : ℂ[X]) (h : RegularAtEnds a b) :
    a.natDegree ≤ 3 ∧ b = 0 := by
  obtain ⟨c,d,e⟩ := h
  constructor
  · by_contra! h
    have he := no_negative_degree a c 3 0 (by omega)
      (fun z hz => by simpa using (e z hz).1)
    simp [he] at h
  · exact no_negative_degree b d 0 3 (by omega) (fun z hz => by simpa using (e z hz).2)

/-- The three opposite lifts of the orbit must be cancelled by the
numerator. Together with the two infinity-chart conditions this forces
the ratio to be constant. The conclusion is a polynomial identity. -/
theorem orbit_section_constant (u v : ℂ) (hu : u ≠ 0) (a b : ℂ[X])
    (h : RegularAtEnds a b)
    (opposite : ∀ x : ℂ, x^3 = u → a.eval x - v * b.eval x = 0) :
    ∃ k : ℂ, a = (X^3-C u)*C k ∧ b = 0 := by
  obtain ⟨ha,rfl⟩ := numerator_bound a b h
  by_cases az : a = 0
  · exact ⟨0, by simp [az], rfl⟩
  let q : ℂ[X] := X^3-C u
  have hq : q.Monic := monic_X_pow_sub_C _ (by decide)
  have sep : q.Separable := separable_X_pow_sub_C _ (by norm_num) hu
  have dvd : q ∣ a := by
    apply (IsAlgClosed.splits q).dvd_of_roots_le_roots hq.ne_zero
    apply (Multiset.le_iff_subset (nodup_roots sep)).mpr
    intro x hx
    have he : x^3 = u := by
      have ex := (mem_roots hq.ne_zero).mp hx
      simpa [IsRoot, q, sub_eq_zero] using ex
    exact (mem_roots az).mpr (by simpa [IsRoot] using opposite x he)
  obtain ⟨p,hp⟩ := dvd
  have nz : p ≠ 0 := by intro he; simp [he] at hp; exact az hp
  have hd : q.natDegree = 3 := natDegree_X_pow_sub_C
  rw [hp, natDegree_mul hq.ne_zero nz, hd] at ha
  have ep : p.natDegree = 0 := by omega
  exact ⟨p.coeff 0, hp.trans (congrArg (q * ·) (eq_C_of_natDegree_eq_zero ep)), rfl⟩

end OG10Bridge
