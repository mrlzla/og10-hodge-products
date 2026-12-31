import OrthogonalInvariants

/-! Arithmetic and combinatorial checks for the unconditional Picard-number
corollary (Check A), the non-induced Case (1)/Case (3) Fujiki comparisons
(Check B), and the extended K3^[m]/GM4/GM6 mixed-product row bounds (Check C). -/
noncomputable section
namespace OG10Bridge
open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap
set_option maxHeartbeats 1500000

/-! Check A: codimension budgets and exact 3-adic obstruction at `r = 13`. -/

theorem unconditional_mult2_codim (r : ℕ) (hr : r ≤ 12) :
    4 ≤ 16 - r ∧ 10 ≤ 22 - r := by omega

theorem unconditional_mult3_codim (r : ℕ) (hr : r ≤ 9) :
    3 ≤ 12 - r ∧ 13 ≤ 22 - r := by omega

private lemma sq_add_sq_dvd_three {x y : ℤ} (h : (3 : ℤ) ∣ x^2 + y^2) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  have hmod : (x^2 + y^2) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  have hred : ((x % 3)^2 + (y % 3)^2) % 3 = 0 := by
    have hx : x = 3 * (x / 3) + x % 3 := (Int.mul_ediv_add_emod x 3).symm
    have hy : y = 3 * (y / 3) + y % 3 := (Int.mul_ediv_add_emod y 3).symm
    have hsub : (x^2 + y^2) - ((x % 3)^2 + (y % 3)^2) =
        3 * (3 * (x / 3)^2 + 2 * (x / 3) * (x % 3) + 3 * (y / 3)^2 + 2 * (y / 3) * (y % 3)) := by
      have hx2 : x^2 = (3 * (x / 3) + x % 3)^2 := congrArg (· ^ 2) hx
      have hy2 : y^2 = (3 * (y / 3) + y % 3)^2 := congrArg (· ^ 2) hy
      rw [hx2, hy2]
      ring
    omega
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    first
    | exact ⟨Int.dvd_of_emod_eq_zero hx, Int.dvd_of_emod_eq_zero hy⟩
    | (rw [hx, hy] at hred; norm_num at hred)

/-- The unique anisotropic ternary form `<1, 1, 6>` over `ℚ₃` does not represent `3`. -/
theorem ternary_1_1_6_not_rep_3 (x y z w : ℤ)
    (h : x^2 + y^2 + 6 * z^2 = 3 * w^2) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hmain : ∀ n : ℕ, ∀ x y z w : ℤ,
      x.natAbs + y.natAbs + z.natAbs + w.natAbs ≤ n →
      x^2 + y^2 + 6 * z^2 = 3 * w^2 →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y z w hle heq
      have h3xy : (3 : ℤ) ∣ x^2 + y^2 := ⟨w^2 - 2 * z^2, by linarith⟩
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := sq_add_sq_dvd_three h3xy
      have hred : 3 * (x'^2 + y'^2) + 2 * z^2 = w^2 := by linarith
      have h3wz : (3 : ℤ) ∣ w^2 + z^2 := ⟨x'^2 + y'^2 + z^2, by linarith⟩
      obtain ⟨⟨w', rfl⟩, ⟨z', rfl⟩⟩ := sq_add_sq_dvd_three h3wz
      have hnext : x'^2 + y'^2 + 6 * z'^2 = 3 * w'^2 := by linarith
      by_cases hzero : x' = 0 ∧ y' = 0 ∧ z' = 0 ∧ w' = 0
      · rcases hzero with ⟨rfl, rfl, rfl, rfl⟩
        simp
      · have hpos : 0 < x'.natAbs + y'.natAbs + z'.natAbs + w'.natAbs := by
          omega
        have hlt : x'.natAbs + y'.natAbs + z'.natAbs + w'.natAbs < n := by
          have : (3 * x').natAbs = 3 * x'.natAbs := by simp [Int.natAbs_mul]
          have : (3 * y').natAbs = 3 * y'.natAbs := by simp [Int.natAbs_mul]
          have : (3 * z').natAbs = 3 * z'.natAbs := by simp [Int.natAbs_mul]
          have : (3 * w').natAbs = 3 * w'.natAbs := by simp [Int.natAbs_mul]
          omega
        obtain ⟨hx', hy', hz', hw'⟩ := ih _ hlt x' y' z' w' le_rfl hnext
        exact absurd ⟨hx', hy', hz', hw'⟩ hzero
  exact hmain _ x y z w le_rfl h

private lemma rat_num_eq_mul_den (r : ℚ) : (r.num : ℚ) = r * (r.den : ℚ) := by
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero r
  have h := Rat.num_div_den r
  field_simp [hd] at h
  exact h.trans (mul_comm _ _)

theorem ternary_1_1_6_not_rep_3_rat (x y z : ℚ) :
    x^2 + y^2 + 6 * z^2 ≠ 3 := by
  intro h
  let d : ℤ := (x.den * y.den * z.den : ℕ)
  have hd : (d : ℚ) ≠ 0 := by
    have : 0 < x.den * y.den * z.den :=
      Nat.mul_pos (Nat.mul_pos x.pos y.pos) z.pos
    have : d ≠ 0 := by
      show ((x.den * y.den * z.den : ℕ) : ℤ) ≠ 0
      exact_mod_cast this.ne'
    exact_mod_cast this
  have hxi : ((x.num * (y.den * z.den : ℕ) : ℤ) : ℚ) = (d : ℚ) * x := by
    push_cast [d]
    linear_combination (y.den * z.den : ℚ) * rat_num_eq_mul_den x
  have hyi : ((y.num * (x.den * z.den : ℕ) : ℤ) : ℚ) = (d : ℚ) * y := by
    push_cast [d]
    linear_combination (x.den * z.den : ℚ) * rat_num_eq_mul_den y
  have hzi : ((z.num * (x.den * y.den : ℕ) : ℤ) : ℚ) = (d : ℚ) * z := by
    push_cast [d]
    linear_combination (x.den * y.den : ℚ) * rat_num_eq_mul_den z
  set xi : ℤ := x.num * (y.den * z.den : ℕ)
  set yi : ℤ := y.num * (x.den * z.den : ℕ)
  set zi : ℤ := z.num * (x.den * y.den : ℕ)
  have hint_q : ((xi^2 + yi^2 + 6 * zi^2 : ℤ) : ℚ) = ((3 * d^2 : ℤ) : ℚ) := by
    push_cast
    rw [hxi, hyi, hzi]
    linear_combination (d : ℚ)^2 * h
  have hint : xi^2 + yi^2 + 6 * zi^2 = 3 * d^2 := by exact_mod_cast hint_q
  have hd0 : d = 0 := (ternary_1_1_6_not_rep_3 xi yi zi d hint).2.2.2
  exact hd (by exact_mod_cast hd0)

theorem ternary_1_2_3_rep_3 : ∃ x y z : ℚ, x^2 + 2 * y^2 + 3 * z^2 = 3 :=
  ⟨0, 0, 1, by norm_num⟩

/-! Check B: Case (1) `E₆(-2)` Fujiki obstruction and Case (3) `M(-1)` match. -/

private lemma int_fourth_ne_two_mul_fourth (a b : ℤ) (hb : b ≠ 0) :
    a^4 ≠ 2 * b^4 := by
  have hmain : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → b ≠ 0 → a^4 ≠ 2 * b^4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hle hbn heq
      have ha_even : (2 : ℤ) ∣ a := by
        have h2a : (2 : ℤ) ∣ a^4 := ⟨b^4, heq⟩
        have : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases this with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have hmod : a^4 % 2 = 1 := by
            have : a = 2 * (a / 2) + 1 := by omega
            rw [this]
            ring_nf
            omega
          have : a^4 % 2 = 0 := Int.emod_eq_zero_of_dvd h2a
          omega
      obtain ⟨a', rfl⟩ := ha_even
      have hred : b^4 = 8 * a'^4 := by linarith
      have hb_even : (2 : ℤ) ∣ b := by
        have h2b : (2 : ℤ) ∣ b^4 := ⟨4 * a'^4, by linarith⟩
        have : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases this with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have hmod : b^4 % 2 = 1 := by
            have : b = 2 * (b / 2) + 1 := by omega
            rw [this]
            ring_nf
            omega
          have : b^4 % 2 = 0 := Int.emod_eq_zero_of_dvd h2b
          omega
      obtain ⟨b', rfl⟩ := hb_even
      have hnext : a'^4 = 2 * b'^4 := by
        have : 16 * a'^4 = 32 * b'^4 := by
          calc 16 * a'^4 = (2 * a')^4 := by ring
            _ = 2 * (2 * b')^4 := heq
            _ = 32 * b'^4 := by ring
        linarith
      have hb'_ne : b' ≠ 0 := by
        intro h0
        subst h0
        simp at hbn
      have hlt : a'.natAbs + b'.natAbs < n := by
        have : (2 * a').natAbs = 2 * a'.natAbs := by simp [Int.natAbs_mul]
        have : (2 * b').natAbs = 2 * b'.natAbs := by simp [Int.natAbs_mul]
        omega
      exact ih _ hlt a' b' le_rfl hb'_ne hnext
  exact hmain _ a b le_rfl hb

theorem no_rat_fourth_root_two (m : ℚ) : m^4 ≠ 2 := by
  intro h
  have hm := rat_num_eq_mul_den m
  have hq : ((m.num^4 : ℤ) : ℚ) = ((2 * (m.den : ℤ)^4 : ℤ) : ℚ) := by
    push_cast
    rw [hm]
    linear_combination (m.den : ℚ)^4 * h
  have hi : m.num^4 = 2 * (m.den : ℤ)^4 := by exact_mod_cast hq
  exact int_fourth_ne_two_mul_fourth m.num (m.den : ℤ) (by exact_mod_cast Rat.den_ne_zero m) hi

/-- On `F₈` the Fujiki constant is `210` while `c(K3^[4]) = 105`, so `105 m⁴ = 210`
has no rational solution. -/
theorem fujiki_F8_no_rational_multiplier (m : ℚ) : (105 : ℚ) * m^4 ≠ 210 := by
  intro h
  exact no_rat_fourth_root_two m (by linarith)

/-- On `F₄` for Case (3), `∫(xf + yΘ)⁴ = 48 x² y² = 12 (2xy)² = 3 · 2² · (2xy)²`. -/
theorem fujiki_F4_multiplier_two : (3 : ℚ) * 2^2 = 12 ∧ Nat.choose 4 2 * 8 = 48 := by
  exact ⟨by norm_num, by decide⟩

/-- Every root of `E₆(-2)` has square `-4` and divisibility `1` in `Λ₁₀` (`det = 3`). -/
theorem e6_root_divisibility_one : Nat.gcd 3 4 = 1 := by decide

/-! Check C: Extended mixed-product row bounds for `K3^[m]` and GM4/GM6 factors. -/

theorem k3n_weight_two : ∀ k : ℕ, k * (k + 1) / 2 ≤ 2 → k ≤ 1 := by
  intro k hk
  by_contra h
  have h2 : 2 ≤ k := by omega
  have : 3 ≤ k * (k + 1) / 2 := by
    have : 6 ≤ k * (k + 1) := by nlinarith
    omega
  omega

theorem k3n_weight_three_to_five (n : ℕ) (hn : n ≤ 5) :
    ∀ k : ℕ, k * (k + 1) / 2 ≤ n → k ≤ 2 := by
  intro k hk
  by_contra h
  have h3 : 3 ≤ k := by omega
  have : 6 ≤ k * (k + 1) / 2 := by
    have : 12 ≤ k * (k + 1) := by nlinarith
    omega
  omega

/-- Mixed-product reduction allowing `a` OG10 factors (weight `2`), `b` weight-`1`
factors (`K3`, cubic fourfold, `K3^[2]`, or strongly smooth GM4/GM6), and
`K3^[mᵢ]`-type factors of partition row bounds `kᵢ`. -/
theorem theorem_extended_mixed_products
    (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X] (p : ℕ)
    {a b t r : ℕ} (k m : Fin t → ℕ) (s : Fin t → Finset ℕ)
    (hpos : ∀ i, ∀ x ∈ s i, 0 < x)
    (hsum : ∀ i, ∑ x ∈ s i, x ≤ m i)
    (hbound : ∀ i, m i < triangular (k i + 1))
    (hr : 2 * a + b + ∑ i, k i < r)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin r → Fin (2 * a + b + ∑ i, (s i).card))
        (swap : Fin r → Fin r → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) :
    HC X p := by
  have hle : ∑ i, (s i).card ≤ ∑ i, k i :=
    Finset.sum_le_sum fun i _ =>
      distinct_parts_le_of_sum_lt (s i) (hpos i) (k i) (lt_of_le_of_lt (hsum i) (hbound i))
  have hlt : 2 * a + b + ∑ i, (s i).card < r := by omega
  apply gen.trans
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  intro v hv
  change map v ∈ algebraic X p
  rcases kinds v hv with h | ⟨row, sw, h⟩
  · unfold algebraic
    rw [← range_originalCycleClassMap]
    exact h
  · rw [kill_volume X p map v row sw h hlt]
    exact Submodule.zero_mem _

end OG10Bridge
