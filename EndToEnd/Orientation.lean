import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
Arithmetic orientation-character elimination (`orientation.md`): an integral
matrix of determinant `±1` that is congruent to the identity modulo an odd
integer `p ≥ 3` necessarily has determinant `+1`.
-/
namespace OG10Bridge

theorem det_eq_one_of_mod_odd_prime {r p : ℕ} (hp : 3 ≤ p)
    (M : Matrix (Fin r) (Fin r) ℤ)
    (hdet : M.det = 1 ∨ M.det = -1)
    (hmod : ∀ i j, (p : ℤ) ∣ (M i j - (1 : Matrix (Fin r) (Fin r) ℤ) i j)) :
    M.det = 1 := by
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmap : f.mapMatrix M = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, f]
    have h0 : ((M i j - (1 : Matrix (Fin r) (Fin r) ℤ) i j : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hmod i j)
    rw [Int.cast_sub] at h0
    have h1 : ((1 : Matrix (Fin r) (Fin r) ℤ) i j : ZMod p) = (1 : Matrix (Fin r) (Fin r) (ZMod p)) i j := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1] at h0
    exact sub_eq_zero.mp h0
  have hd : (M.det : ZMod p) = 1 := by
    have := RingHom.map_det f M
    rw [hmap, Matrix.det_one] at this
    exact this
  rcases hdet with h | h
  · exact h
  · rw [h] at hd
    have hsub : ((-1 - 1 : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, hd]
      simp
    have hdvd : (p : ℤ) ∣ (-2 : ℤ) := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (-1 - 1) p).mp hsub
    have hdvd2 : p ∣ 2 := by
      have : (p : ℤ) ∣ (2 : ℤ) := by simpa using dvd_neg.mpr hdvd
      exact Int.natCast_dvd_natCast.mp this
    have := Nat.le_of_dvd (by decide) hdvd2
    omega

theorem odd_rank_neg_det_sign (r : ℕ) (hr : Odd r) :
    (-1 : ℤ) ^ r = -1 :=
  Odd.neg_one_pow hr

theorem rank_eleven_neg_det_sign :
    (-1 : ℤ) ^ 11 = -1 := by
  decide

end OG10Bridge
