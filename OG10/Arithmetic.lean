import ThreeSquaresLib.Main
import Mathlib.Tactic

/-! Integral normal-line witnesses. The variables in the constructors are unbounded. -/
namespace OG10

theorem threeOdd (n : ℕ) (odd : n % 2 = 1) (good : n % 8 ≠ 7) :
    ∃ a b c : ℤ, a^2 + b^2 + c^2 = (n : ℤ) := by
  apply ThreeSquares.sum_three_sq_of_not
  rintro ⟨i, j, e⟩
  cases i with
  | zero => simp at e; omega
  | succ i =>
    have : 4 ∣ n := ⟨4^i * (8*j+7), by rw [e]; ring⟩
    omega

/-- Order two. The last equality is the projected normal square. -/
theorem twoFamily (d : ℕ) (hd : d % 3 = 1) :
    ∃ k a b c : ℤ, 0 < k ∧ k = 1 + a^2+b^2+c^2 ∧
      2*k - (1+1+a^2+(-a)^2+b^2+(-b)^2+c^2+(-c)^2) = 0 ∧
      9*k-6 = 48*(d:ℤ) := by
  let n := (16*d-1)/3
  have hn : n % 8 = 5 := by dsimp [n]; omega
  obtain ⟨a,b,c,h⟩ := threeOdd n (by omega) (by omega)
  refine ⟨(n:ℤ)+1,a,b,c,by omega,by linarith,?_,?_⟩
  · linarith
  · dsimp [n]; omega

/-- Order five. Apply Legendre after removing a factor of four. -/
theorem fiveFamily (d : ℕ) (hd : d % 3 = 1) :
    ∃ k a b c : ℤ, 0 < k ∧ 2*k - 6 - 4*(a^2+b^2+c^2) = 0 ∧
      18*k-6 = 192*(d:ℤ) := by
  let n := (4*d-1)/3
  have hn : n % 8 = 1 ∨ n % 8 = 5 := by dsimp [n]; omega
  obtain ⟨a,b,c,h⟩ := threeOdd n (by omega) (by omega)
  refine ⟨3+8*(n:ℤ),2*a,2*b,2*c,by omega,?_,?_⟩
  · linarith
  · dsimp [n]; omega

theorem parity (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h <;> rw [h] <;> decide

/-- Order three. The two E6 blocks contain the even-sum D5 vectors.
The inner product of the first vector with (1,-1,0,0,0) is -1. -/
theorem threeBlocks (k : ℕ) (hk : k > 0) :
    ∃ j a b c : ℤ, (j+1)^2 + j^2 + a^2+b^2+c^2 = 2*(k:ℤ) ∧
      2 ∣ (j+1+j+a+b+c) ∧ -(j+1)+j = -1 := by
  let j : ℕ := if (2*k-1)%8 = 7 then 1 else 0
  let n := 2*k-1-2*j*(j+1)
  have hc : n%2=1 ∧ n%8≠7 ∧
      (n:ℤ)+((j:ℤ)+1)^2+(j:ℤ)^2=2*(k:ℤ) := by
    dsimp [n,j]
    split <;> norm_num <;> omega
  obtain ⟨a,b,c,h⟩ := threeOdd n hc.1 hc.2.1
  have e : ((j:ℤ)+1)^2+(j:ℤ)^2+a^2+b^2+c^2=2*(k:ℤ) := by linarith [hc.2.2]
  refine ⟨j,a,b,c,e,?_,by ring⟩
  have p := parity ((j:ℤ)+1)
  have q := parity (j:ℤ)
  have u := parity a
  have v := parity b
  have w := parity c
  omega

theorem threeFamily (m : ℕ) (hm : 0 < m) :
    ∃ k j a b c : ℤ, k>0 ∧
      2*(k+1) - ((j+1)^2+j^2+a^2+b^2+c^2) - 2 = 0 ∧
      2 ∣ (j+1+j+a+b+c) ∧ -6+6*(2*(k+1)-1)=36*(m:ℤ) := by
  obtain ⟨j,a,b,c,h,par,_⟩ := threeBlocks (3*m) (by omega)
  refine ⟨((3*m:ℕ):ℤ),j,a,b,c,by omega,by linarith,par,?_⟩
  push_cast
  ring

theorem rankBudget :
    24 - 8 - 1 = 15 ∧ 24 - 12 - 1 = 11 ∧ 24 - 16 - 1 = 7 ∧
    24 - 11 ≥ (7 + 1) + 3 ∧ 24 - 7 ≥ (4 + 1) + 3 := by decide

end OG10
