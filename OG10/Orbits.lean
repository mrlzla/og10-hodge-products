import Mathlib.Tactic

namespace OG10

section Pencils
variable {K : Type*} [Field K]

theorem conicParam (a b t : K) :
    a^2*(t*b^2)=t*(a*b)^2 := by ring

theorem orderThreeBranch (a b t : K) :
    (a^2)^6+(t*b^2)^6+(a*b)^6 = a^12+a^6*b^6+t^6*b^12 := by ring

theorem orderFiveBranch (a b t : K) :
    (a^2)^5*(a*b)+(t*b^2)^5*(a*b)+(a^2)^3*(t*b^2)^3+(a*b)^6 =
    a*b*(a^10+(t^3+1)*a^5*b^5+t^5*b^10) := by ring

/-- After multiplying the affine partial derivatives by the coordinates. -/
theorem affineFive [CharZero K] (x y : K)
    (dx : 5*x^5+3*(x*y)^3=0) (dy : 5*y^5+3*(x*y)^3=0)
    (f : x^5+y^5+(x*y)^3+1=0) : False := by
  have hc : (x*y)^3=5 := by linear_combination dx + dy - 5*f
  have hx : x^5 = -3 := by linear_combination dx / 5 - 3 * hc / 5
  have hy : y^5 = -3 := by linear_combination dy / 5 - 3 * hc / 5
  have eq : ((x*y)^3)^5=(x^5*y^5)^3 := by ring
  rw [hc,hx,hy] at eq
  norm_num at eq

theorem distinct_power_roots (u c d : K) (m : ℕ)
    (root : (u^m)^2+c*u^m+d=0) (disc : c^2-4*d ≠ 0)
    (du : 2*u^m+c=0) : False := by
  apply disc
  linear_combination (2*u^m+c)*du - 4*root

theorem quotientGenus (p g f g' : ℤ)
    (cases : (p=2 ∧ g=2 ∧ f=2) ∨ (p=3 ∧ g=5 ∧ f=4) ∨ (p=5 ∧ g=5 ∧ f=2))
    (rh : 2*g-2 = p*(2*g'-2)+f*(p-1)) : g'=1 := by
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> linarith

theorem reducible_euler (d : ℤ) (bound : d ≤ 3) : d-2+1-2 ≤ 0 := by omega

theorem conic_checks :
    (1+((2:ℤ)^3))^2-4*2^5 = -47 ∧ 4*(1:ℤ)^6 ≠ 1 ∧
    (3:ℤ)-2+1-2=0 ∧ 2*(3-2+1)-2=(2:ℤ) := by norm_num

theorem wall_bound (sq : ℤ) (nonpos : sq ≤ 0) :
    2*(sq+2)+(4-sq)-1 ≤ 7 := by omega

/-- Pullback of a form multiplies it by ±p; the surface map has degree p. -/
theorem restriction_multiplier (p c q : K) (hp : p ≠ 0) (hq : q ≠ 0)
    (integration : p*(c*q)=p^2*q) : c=p := by
  apply mul_right_cancel₀ hq
  apply mul_left_cancel₀ hp
  rw [integration]
  ring

/-- Mukai hyperbolic plane calculation with c = H · u. -/
theorem mukai_perp (r c t : ℤ) :
    (t = 0 ∧ c-r-t=0) ↔ (r=c ∧ t=0) := by omega

/-- Pure degree two input: the line term paired with an orthogonal divisor drops out. -/
theorem remove_inverse_twist (r ω B D : K) (perp : D*ω = 0) :
    (D-r*B)*ω = r*(-B*ω) := by linear_combination perp
end Pencils

end OG10
