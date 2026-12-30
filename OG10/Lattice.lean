import Mathlib.Tactic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-! The integral transvection, the scaled hyperbolic summand and wall Gram systems. -/
namespace OG10
section Lattice
variable {V : Type*} [AddCommGroup V]
variable (B : V →ₗ[ℤ] V →ₗ[ℤ] ℤ)

/-- Here a is half the norm of z, an integer for an even lattice. -/
def move (u z : V) (a : ℤ) (v : V) : V :=
  v + B u v • z - (B z v + a * B u v) • u

theorem move_pair (symm : ∀ v w, B v w = B w v) (u z : V) (a : ℤ)
    (hu : B u u = 0) (hz : B z z = 2*a) (huz : B u z = 0) (v w : V) :
    B (move B u z a v) (move B u z a w) = B v w := by
  have hv := symm v u
  have ht := symm v z
  have hzu : B z u = 0 := (symm z u).trans huz
  simp only [move, map_add, map_sub, map_zsmul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu, hz, huz, hzu, hv, ht]
  ring

theorem move_inverse (symm : ∀ v w, B v w = B w v) (u z : V) (a : ℤ)
    (hu : B u u = 0) (hz : B z z = 2*a) (huz : B u z = 0) (v : V) :
    move B u (-z) a (move B u z a v) = v := by
  have hzu : B z u = 0 := (symm z u).trans huz
  simp only [move, map_neg, map_add, map_sub, map_zsmul, LinearMap.neg_apply,
    smul_eq_mul, hu, hz, huz, hzu]
  module

theorem exceptional_move (x b δ : V) (hx : B x δ = 0) (hb : B b δ = -3) :
    move B x b (-1) δ = δ + (3:ℤ) • x := by
  simp only [move,hx,hb]
  module

theorem exceptional_norm (x δ : V) (hx : B x x = 0)
    (hl : B x δ = 0) (hr : B δ x = 0) (hd : B δ δ = -6) :
    B (δ + (3:ℤ) • x) (δ + (3:ℤ) • x) = -6 := by
  simp [map_add, hx,hl,hr,hd]

theorem exceptional_divisibility (x δ b : V) (h : ∀ y, 3 ∣ B δ y)
    (hb : B δ b = -3) (hx : B x b = 0) :
    (∀ y, 3 ∣ B (δ + (3:ℤ) • x) y) ∧ B (δ + (3:ℤ) • x) b = -3 := by
  constructor
  · intro y
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact dvd_add (h y) (dvd_mul_right _ _)
  · simp [map_add, hb, hx]

/-- Integral U(2) splitting: the coefficients exist for every vector, and are unique. -/
theorem split_twice (P Q : V) (pp : B P P = 0) (qq : B Q Q = 0)
    (pq : B P Q = 2) (qp : B Q P = 2)
    (evenP : ∀ x, 2 ∣ B P x) (evenQ : ∀ x, 2 ∣ B Q x) (x : V) :
    ∃! c : ℤ × ℤ, B P (x - (c.1 • P + c.2 • Q)) = 0 ∧
                    B Q (x - (c.1 • P + c.2 • Q)) = 0 := by
  obtain ⟨m,hm⟩ := evenQ x
  obtain ⟨n,hn⟩ := evenP x
  refine ⟨(m,n),?_,?_⟩
  · simp [map_sub,map_add,pp,qq,pq,qp,hm,hn] <;> norm_num <;> ring <;> simp
  · rintro ⟨a,b⟩ hab
    simp only [map_sub,map_add,map_zsmul,smul_eq_mul,pp,qq,pq,qp,hm,hn] at hab
    apply Prod.ext <;> dsimp <;> simp at hab <;> omega
end Lattice

/-- Pairing obtained by expanding the two E8 coordinates in the involution case. -/
def Kpair (k dDot m n M N : ℤ) : ℤ :=
  2*dDot+(4*k-2)*(m-n)*(M-N)+m*N+n*M

theorem K_expansion (k m n M N dd : ℤ) :
    2*k*(m-n)*(M-N)+dd+
      ((-2*k)*(m-n)*(M-N)-(m-n)*(1-2*k)*(M-N)-
      (M-N)*(1-2*k)*(m-n)+dd)+m*N+n*M = Kpair k dd m n M N := by
  unfold Kpair; ring

theorem K_null (k : ℤ) :
    Kpair k (-8*k+4) 2 0 2 0 = 0 ∧ Kpair k (-8*k+5) 2 0 2 0 = 2 := by
  unfold Kpair; constructor <;> ring

theorem K_even (k m n wd : ℤ) :
    Kpair k (2*((1-2*k)*(m-n))+wd) 2 0 m n = 2*(wd+n) := by
  unfold Kpair; ring

theorem K_constraint (k : ℤ) : 2*(-2*k)+2 = (1-2*k)*(2-0) := by ring

theorem K_parity (k d m n : ℤ) (he : 2 ∣ d) (hu : Kpair k d m n m n = 0) :
    2 ∣ m ∧ 2 ∣ n := by
  obtain ⟨s,rfl⟩ := he
  have h : 4 ∣ 2*(m*m-m*n+n*n) := by
    refine ⟨-(s+(k-1)*(m-n)^2),?_⟩
    unfold Kpair at hu
    linarith
  have h' : (m*m-m*n+n*n)%2=0 := by omega
  rw [Int.add_emod,Int.sub_emod,Int.mul_emod m m,Int.mul_emod m n,
    Int.mul_emod n n] at h'
  rcases (show m%2=0 ∨ m%2=1 by omega) with a|a <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with b|b <;>
    simp [a,b] at h' ⊢ <;> omega

/-- The order-five walls have Gram 11ᵀ-5I. Its kernel is zero. -/
theorem gramFive (x : Fin 4 → ℚ)
    (ker : ∀ i, (∑ j, x j) - 5*x i = 0) : ∀ i, x i = 0 := by
  have a := ker 0
  have b := ker 1
  have c := ker 2
  have d := ker 3
  simp only [Fin.sum_univ_succ] at a b c d
  intro i
  fin_cases i <;> norm_num at * <;> linarith

theorem wall_difference (a b : ℚ) (ha : a = -2) (hb : b = -2) :
    a + b - 2*0 = -4 := by linarith

theorem swap_norm (k : ℚ) : -6 + 9*(2*k+2*(-2*k)/4) = 9*k-6 := by ring
theorem triple_norm (s : ℚ) : -6 + 3*0 + 2*(s+s+s) = -6+6*s := by ring
theorem five_norm (k : ℚ) : -6 + 9*(2*k) = 18*k-6 := by ring

end OG10
