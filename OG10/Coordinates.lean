import OG10.Lattice
import OG10.Arithmetic

/-! The involution coordinates are computed in twice the E8 lattice, so
that the spinor coset, including the second null vector, stays integral. -/
namespace OG10
abbrev Vec8 := Fin 8 → ℤ

def pairing4 (x y : Vec8) : ℤ := - ∑ i, x i * y i
def twiceR (a b c : ℤ) : Vec8 := ![2,-2,2*a,-2*a,2*b,-2*b,2*c,-2*c]
def twiceW : Vec8 := ![-4,0,0,0,0,0,0,0]
def twiceW' : Vec8 := ![-3,1,1,1,1,1,1,1]

theorem E8norms (a b c : ℤ) :
    pairing4 (twiceR a b c) (twiceR a b c) = -8*(1+a^2+b^2+c^2) ∧
    pairing4 twiceW (twiceR a b c) = 8 ∧
    pairing4 twiceW' (twiceR a b c) = 8 ∧
    pairing4 twiceW twiceW = -16 ∧ pairing4 twiceW' twiceW' = -16 ∧
    pairing4 twiceW twiceW' = -12 := by
  simp [pairing4, twiceR, twiceW, twiceW', Fin.sum_univ_succ] <;> ring

def doubledE8 (v : Vec8) : Prop :=
  (∀ i, v i % 2 = 0) ∧ 4 ∣ (∑ i, v i) ∨ (∀ i, v i % 2 = 1) ∧ 4 ∣ (∑ i, v i)

theorem E8membership (a b c : ℤ) :
    doubledE8 (twiceR a b c) ∧ doubledE8 twiceW ∧ doubledE8 twiceW' := by
  refine ⟨Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩,Or.inr ⟨?_,?_⟩⟩
  · intro i; fin_cases i <;> norm_num [twiceR] <;> omega
  · simp [twiceR, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> decide
  · norm_num [twiceW, Fin.sum_univ_succ]
  · intro i; fin_cases i <;> decide
  · norm_num [twiceW', Fin.sum_univ_succ]

theorem E8null (k a b c : ℤ) (hk : k=1+a^2+b^2+c^2) :
    let r := twiceR a b c
    let x := 2 • r + twiceW
    let y := 2 • r + twiceW'
    pairing4 x r = 4*((1-2*k)*2) ∧ pairing4 y r = 4*((1-2*k)*2) ∧
    Kpair k (pairing4 x x / 4) 2 0 2 0 = 0 ∧
    Kpair k (pairing4 y y / 4) 2 0 2 0 = 0 ∧
    Kpair k (pairing4 x y / 4) 2 0 2 0 = 2 := by
  let r := twiceR a b c
  let x := (2:ℕ) • r + twiceW
  let y := (2:ℕ) • r + twiceW'
  have data :
      pairing4 x r = 4*((1-2*k)*2) ∧ pairing4 y r = 4*((1-2*k)*2) ∧
      pairing4 x x = 4*(-8*k+4) ∧ pairing4 y y = 4*(-8*k+4) ∧
      pairing4 x y = 4*(-8*k+5) := by
    subst k
    norm_num [x,y,r,pairing4,Fin.sum_univ_succ,twiceR,twiceW,twiceW',two_smul]
    all_goals repeat' first | constructor | ring
  obtain ⟨p,q,l,m,n⟩ := data
  refine ⟨p,q,?_,?_,?_⟩
  · change Kpair k (pairing4 x x / 4) 2 0 2 0 = 0
    rw [l, Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
    exact (K_null k).1
  · change Kpair k (pairing4 y y / 4) 2 0 2 0 = 0
    rw [m, Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
    exact (K_null k).1
  · change Kpair k (pairing4 x y / 4) 2 0 2 0 = 2
    rw [n, Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
    exact (K_null k).2

/-- Verify the five-cycle differences using the cycle incidence pairing. -/
def component (i j : ℕ) : ℤ :=
  if i%5=j%5 then -2 else if (i+1)%5=j%5 ∨ (j+1)%5=i%5 then 1 else 0
def diffGram (i j : Fin 4) : ℤ :=
  component i.val j.val - component i.val (j.val+2) -
  component (i.val+2) j.val + component (i.val+2) (j.val+2)

theorem cycleGram : ∀ i j : Fin 4, diffGram i j = if i=j then -4 else 1 := by decide
theorem adjacent_diff : component 0 0 + component 1 1 - 2*component 0 1 = -6 := by decide

/-- The extra Mukai summand in the twist computation. -/
theorem period_coeff (z t : ℂ) (h : 2*z+t=0) : z = -t/2 := by linear_combination h/2

end OG10
