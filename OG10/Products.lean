import Mathlib.Tactic
import Mathlib.Data.Fintype.Pigeonhole

/-! The sign and row arguments. The invariant theory input is explicit. -/
namespace OG10

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Images of an alternating expression with two arguments in a single
symmetric row vanish. Other tensor factors are included in V. -/
theorem row_cancellation {r n : ℕ} (size : n < r)
    (row : Fin r → Fin n) (v : V)
    (swap : ∀ i j, i ≠ j → row i = row j → v = -v) : v = 0 := by
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt row (by simpa using size)
  have e := swap i j hij he
  have h : (2:ℚ) • v = 0 := by rw [two_smul, ← sub_neg_eq_add, ← e, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- A fixed nonzero projection determines the character on a
multiplicity-one summand. -/
theorem sign_from_projection (T U : V →ₗ[ℚ] V) (β : V) (ne : β ≠ 0)
    (s : ℚ) (scalar : ∀ u, U u = s • T u)
    (fixed₁ : T β = β) (fixed₂ : U β = β) : U = T := by
  have eq : (s-1) • β = 0 := by
    rw [sub_smul,one_smul,← fixed₁, ← scalar, fixed₁, fixed₂, sub_self]
  have es : s = 1 := sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_right ne)
  ext u
  rw [scalar, es, one_smul]

/-- Invariant generators are pairings or projected determinant terms.
This lemma proves the implication for their entire span. -/
theorem span_bound {r a b : ℕ} (size : 2*a+b < r)
    (A Hdg : Submodule ℚ V) (G : Set V)
    (gen : Hdg ≤ Submodule.span ℚ G)
    (types : ∀ v ∈ G, v ∈ A ∨
      ∃ row : Fin r → Fin (2*a+b), ∀ i j, i ≠ j → row i = row j → v = -v) :
    Hdg ≤ A := by
  refine gen.trans (Submodule.span_le.mpr ?_)
  intro v hv
  rcases types v hv with h | ⟨row,hs⟩
  · exact h
  · rw [row_cancellation size row v hs]
    exact A.zero_mem

/-- A split algebraic inclusion descends a spanning result. -/
theorem descent {W : Type*} [AddCommGroup W] [Module ℚ W]
    (i : V →ₗ[ℚ] W) (p : W →ₗ[ℚ] V)
    (split : ∀ v, p (i v) = v)
    (H A : Submodule ℚ V) (I B : Submodule ℚ W)
    (inc : ∀ v ∈ H, i v ∈ I) (ret : ∀ w ∈ B, p w ∈ A) (inv : I ≤ B) :
    H ≤ A := by
  intro v hv
  exact split v ▸ ret (i v) (inv (inc v hv))

theorem mixed_products {W : Type*} [AddCommGroup W] [Module ℚ W]
    {r a b : ℕ} (bound : 2*a+b < r)
    (i : V →ₗ[ℚ] W) (p : W →ₗ[ℚ] V) (split : ∀ v, p (i v) = v)
    (H A : Submodule ℚ V) (I B : Submodule ℚ W) (G : Set W)
    (inc : ∀ v ∈ H, i v ∈ I) (ret : ∀ w ∈ B, p w ∈ A)
    (gen : I ≤ Submodule.span ℚ G)
    (types : ∀ w ∈ G, w ∈ B ∨
      ∃ row : Fin r → Fin (2*a+b), ∀ j k, j ≠ k → row j = row k → w = -w) :
    H ≤ A :=
  descent i p split H A I B inc ret (span_bound bound B I G gen types)

theorem product_ranges (a b : ℕ) :
    (2*a+b < 15 ↔ 2*a+b ≤ 14) ∧
    (2*a+b < 11 ↔ 2*a+b ≤ 10) ∧ (2*a+b < 7 ↔ 2*a+b ≤ 6) := by omega

theorem llv_dimensions :
    Nat.choose 30 5 - Nat.choose 28 3 = 139230 ∧
    26*27*28*23/12 = (37674 : ℕ) ∧ 139230+37674=(176904 : ℕ) := by decide

/-- Arithmetic contradiction in the deepest-stratum computation. -/
theorem impossible_square (a b : ℤ) (coprime : IsCoprime a b)
    (eq : 29*a^2=648*b^2) : False := by
  have prime : Prime (29 : ℤ) := by norm_num
  have h : (29 : ℤ) ∣ 648*b^2 := ⟨a^2, eq.symm⟩
  have hb : (29 : ℤ) ∣ b := prime.dvd_of_dvd_pow
    ((prime.dvd_or_dvd h).resolve_left (by norm_num))
  obtain ⟨k,hk⟩ := hb
  have ha : (29 : ℤ) ∣ a := by
    apply prime.dvd_of_dvd_pow (n := 2)
    refine ⟨648*k^2, ?_⟩
    rw [hk] at eq
    linarith
  obtain ⟨u,v,huv⟩ := coprime
  have h1 : (29 : ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right (show (29 : ℤ) ∣ b from ⟨k,hk⟩) v)
  norm_num at h1

end OG10
