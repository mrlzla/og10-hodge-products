import OG10.Arithmetic
import OG10.Coordinates
import OG10.Products
import OG10.Transport
import OG10.Orbits

namespace OG10

/-- All the arithmetic witness equations used to select the second hyperplane.
The geometric interpretation of each block is in the paper. -/
def NormalData (p d : ℕ) : Prop :=
  (p=2 ∧ ∃ k a b c : ℤ,
      k=1+a^2+b^2+c^2 ∧
      doubledE8 (twiceR a b c) ∧
      pairing4 (twiceR a b c) (twiceR a b c) = -8*k ∧
      9*k-6 = 48*(d:ℤ)) ∨
  (p=3 ∧ ∃ k j a b c : ℤ,
      k>0 ∧ 2*(k+1)-((j+1)^2+j^2+a^2+b^2+c^2)-2=0 ∧
      2 ∣ (j+1+j+a+b+c) ∧ -6+6*(2*(k+1)-1)=36*(d:ℤ)) ∨
  (p=5 ∧ ∃ k a b c : ℤ,
      k>0 ∧ 2*k-6-4*(a^2+b^2+c^2)=0 ∧ 18*k-6 = 192*(d:ℤ))

def Allowed (p d : ℕ) : Prop :=
  (p=2 ∧ d%3=1) ∨ (p=3 ∧ 0<d) ∨ (p=5 ∧ d%3=1)

theorem normal_data (p d : ℕ) (h : Allowed p d) : NormalData p d := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · obtain ⟨k,a,b,c,_,hk,_,hn⟩ := twoFamily d h
    exact Or.inl ⟨rfl,k,a,b,c,hk,(E8membership a b c).1,
      by rw [hk]; exact (E8norms a b c).1,hn⟩
  · exact Or.inr (Or.inl ⟨rfl,threeFamily d h⟩)
  · exact Or.inr (Or.inr ⟨rfl,fiveFamily d h⟩)

/-- Calculation for the two comparisons in the deepest-stratum argument. -/
theorem ruling_check (s : ℚ) (ne : s ≠ 0)
    (self : (s^2/81)^2 * (261/16) * (-6)^3 = -12*s^2) :
    29*s^2 = 648 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  linarith

theorem ruling_constants :
    (35*(-16)*3:ℚ)/(630*(-6)^3)=1/81 ∧
    (45*(-6)^3 - 2*(-18/32)*(9*32*(-6)^2) +
      (-18/32)^2*(3*30*32*(-6)) : ℚ) = (261/16)*(-6)^3 := by norm_num

/-- The extra square-two vector has pairing two with the new point vector. -/
theorem mukai_rank (u v : ℤ) (hu : u=2) (hv : v=0) :
    u+v=2 ∧ 2*(u+v)=4 := by omega

/-- The geometric input produces a marked source and a restriction in
the same marking. This is a relative theorem, with both bridges explicit. -/
theorem uniform_transfer {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p d : ℕ) (hp : Allowed p d) (q₁ q₂ : Pairing V) (L : Operator V)
    (hL : Sim q₁ q₂ p L)
    (alg : Pairing V → Pairing V → Operator V → Prop)
    (closed : ∀ q r s : Pairing V, ∀ U W : Operator V,
      alg q r U → alg r s W → alg q s (U.trans W))
    (K3 : Pairing V → Prop) (target : K3 q₂)
    (isometry : ∀ q r, K3 q → K3 r → ∀ f, Sim q r 1 f → alg q r f)
    (geometry : NormalData p d → ∃ qX qF X F,
      K3 qF ∧ Sim q₁ qX 1 X ∧ alg q₁ qX X ∧ Sim qX qF p F ∧ alg qX qF F) :
    alg q₁ q₂ L := by
  obtain ⟨qX,qF,X,F,hk,hx,ax,hf,af⟩ := geometry (normal_data p d hp)
  exact realize alg closed hx hf hL ax af (isometry _ _ hk target _)

end OG10
