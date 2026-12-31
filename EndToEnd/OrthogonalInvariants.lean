import Transcendental

/-!
Orthogonal group reflections, the `O` vs `SO` sign dichotomy, LLV
sign-character elimination, Theorem 2 mixed-product reductions for
`2a + b < r`, and the Hilbert-scheme staircase bound `b(m)`.
-/
noncomputable section
namespace OG10Bridge

open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap

section Reflections
variable {T : Type*} [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

/-- An invertible linear map preserving a bilinear form. -/
def IsOrthogonal (q : LinearMap.BilinForm ℚ T) (g : T ≃ₗ[ℚ] T) : Prop :=
  ∀ x y, q (g x) (g y) = q x y

/-- An orthogonal transformation of determinant `1`. -/
def IsSpecialOrthogonal (q : LinearMap.BilinForm ℚ T) (g : T ≃ₗ[ℚ] T) : Prop :=
  IsOrthogonal q g ∧ LinearMap.det g.toLinearMap = 1

/-- Every reflection across a non-isotropic vector has determinant `-1`. -/
theorem reflect_det_neg_one (q : LinearMap.BilinForm ℚ T) (_qs : q.IsSymm)
    (z : T) (hz : q z z ≠ 0) :
    LinearMap.det (OG10.Witt.reflect q z hz).toLinearMap = -1 := by
  classical
  let D : Submodule ℚ T := Submodule.span ℚ {z}
  have hnd : ∀ d ∈ D, (∀ d' ∈ D, q d' d = 0) → d = 0 := by
    intro d hd h0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hd
    have hc : q z (c • z) = 0 := h0 z (Submodule.subset_span (Set.mem_singleton z))
    rw [map_smul, smul_eq_mul] at hc
    have : c = 0 := (mul_eq_zero.mp hc).resolve_right hz
    rw [this, zero_smul]
  let K : Submodule ℚ T := orthoSubmodule q D
  have hcompl : IsCompl D K := ortho_isCompl q D hnd
  let bK : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K := Module.finBasis ℚ K
  have hne : z ≠ 0 := by
    intro h
    apply hz
    rw [h, map_zero]
  let bD : Module.Basis Unit ℚ D :=
    Module.Basis.singleton Unit ℚ |>.map
      { toFun := fun c => ⟨c • z, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
        invFun := fun d => (Submodule.mem_span_singleton.mp d.2).choose
        left_inv := fun c => by
          have hc := (Submodule.mem_span_singleton.mp
            (show c • z ∈ D from Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)).choose_spec
          have : ((Submodule.mem_span_singleton.mp
            (show c • z ∈ D from Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)).choose - c) • z = 0 := by
            rw [sub_smul, hc, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hne)
        right_inv := fun d => Subtype.ext (Submodule.mem_span_singleton.mp d.2).choose_spec
        map_add' := fun a b => Subtype.ext (add_smul a b z)
        map_smul' := fun a b => Subtype.ext (smul_assoc a b z) }
  let e : (D × K) ≃ₗ[ℚ] T := Submodule.prodEquivOfIsCompl D K hcompl
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℚ K)) ℚ T := (bD.prod bK).map e
  let d : Unit ⊕ Fin (Module.finrank ℚ K) → ℚ := Sum.elim (fun _ => -1) (fun _ => 1)
  have hmat : LinearMap.toMatrix b b (OG10.Witt.reflect q z hz).toLinearMap =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases j with
    | inl u =>
      have hbj : b (Sum.inl u) = z := by
        change e (bD.prod bK (Sum.inl u)) = z
        have hfst : (bD.prod bK (Sum.inl u)).1 = bD u := Module.Basis.prod_apply_inl_fst bD bK u
        have hsnd : (bD.prod bK (Sum.inl u)).2 = 0 := Module.Basis.prod_apply_inl_snd bD bK u
        change (bD.prod bK (Sum.inl u)).1.1 + (bD.prod bK (Sum.inl u)).2.1 = z
        rw [hfst, hsnd]
        simp [bD]
      have href : (OG10.Witt.reflect q z hz).toLinearMap (b (Sum.inl u)) = - b (Sum.inl u) := by
        rw [hbj]
        change OG10.Witt.mirror q z z = -z
        unfold OG10.Witt.mirror
        have h2 : 2 * q z z / q z z = 2 := mul_div_cancel_right₀ 2 hz
        rw [h2, two_smul]
        abel
      rw [href, map_neg, Finsupp.neg_apply, b.repr_self, Finsupp.single_apply]
      cases i <;> simp [d]
    | inr k =>
      have hbj : b (Sum.inr k) = (bK k).1 := by
        change e (bD.prod bK (Sum.inr k)) = (bK k).1
        have hfst : (bD.prod bK (Sum.inr k)).1 = 0 := Module.Basis.prod_apply_inr_fst bD bK k
        have hsnd : (bD.prod bK (Sum.inr k)).2 = bK k := Module.Basis.prod_apply_inr_snd bD bK k
        change (bD.prod bK (Sum.inr k)).1.1 + (bD.prod bK (Sum.inr k)).2.1 = (bK k).1
        rw [hfst, hsnd]
        simp
      have horth : q z (b (Sum.inr k)) = 0 := by
        rw [hbj]
        exact (bK k).2 z (Submodule.subset_span (Set.mem_singleton z))
      have href : (OG10.Witt.reflect q z hz).toLinearMap (b (Sum.inr k)) = b (Sum.inr k) :=
        OG10.Witt.fixed q z hz _ horth
      rw [href, b.repr_self, Finsupp.single_apply]
      cases i <;> simp [d, eq_comm]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
  simp [d]

/-- On any positive-dimensional finite-dimensional rational space with a
symmetric nondegenerate form, there exists an orthogonal transformation of
determinant `-1`. -/
theorem exists_neg_det_isometry (q : LinearMap.BilinForm ℚ T)
    (qs : q.IsSymm) (qn : q.Nondegenerate) (hpos : 0 < Module.finrank ℚ T) :
    ∃ g : T ≃ₗ[ℚ] T, IsOrthogonal q g ∧ LinearMap.det g.toLinearMap = -1 := by
  classical
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ :=
    LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp qs)
  let i : Fin (Module.finrank ℚ T) := ⟨0, hpos⟩
  have hz : q (b i) (b i) ≠ 0 := hb.not_isOrtho_basis_self_of_separatingLeft qn.1 i
  exact ⟨OG10.Witt.reflect q (b i) hz,
    OG10.Witt.isometry q qs (b i) hz,
    reflect_det_neg_one q qs (b i) hz⟩

end Reflections

section SignDichotomy
variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Even (`+1`) projector for an involution over `ℚ`. -/
def evenPart (σ : W →ₗ[ℚ] W) : W →ₗ[ℚ] W := (2⁻¹ : ℚ) • (LinearMap.id + σ)

/-- Odd (`-1`) projector for an involution over `ℚ`. -/
def oddPart (σ : W →ₗ[ℚ] W) : W →ₗ[ℚ] W := (2⁻¹ : ℚ) • (LinearMap.id - σ)

theorem evenPart_add_oddPart (σ : W →ₗ[ℚ] W) :
    evenPart σ + oddPart σ = LinearMap.id := by
  ext w
  simp only [evenPart, oddPart, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sub_apply]
  module

theorem comp_evenPart (σ : W →ₗ[ℚ] W) (hσ : σ.comp σ = LinearMap.id) :
    σ.comp (evenPart σ) = evenPart σ := by
  ext w
  have hw : σ (σ w) = w := DFunLike.congr_fun hσ w
  simp only [evenPart, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add, hw]
  congr 1
  exact add_comm _ _

theorem comp_oddPart (σ : W →ₗ[ℚ] W) (hσ : σ.comp σ = LinearMap.id) :
    σ.comp (oddPart σ) = -oddPart σ := by
  ext w
  have hw : σ (σ w) = w := DFunLike.congr_fun hσ w
  simp only [oddPart, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, map_smul, map_sub, hw]
  module

/-- Dichotomy for an invariant subspace under an involution over `ℚ`: either
it contains a nonzero `-1`-eigenvector, or the involution acts trivially on it. -/
theorem sign_dichotomy (σ : W →ₗ[ℚ] W) (hσ : σ.comp σ = LinearMap.id)
    (A : Submodule ℚ W) (hinv : ∀ w ∈ A, σ w ∈ A) :
    (∃ w ∈ A, σ w = -w ∧ w ≠ 0) ∨ (∀ w ∈ A, σ w = w) := by
  by_cases h : ∀ w ∈ A, oddPart σ w = 0
  · right
    intro w hw
    have h0 : (2⁻¹ : ℚ) • (w - σ w) = 0 := h w hw
    have hsub : w - σ w = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hsub).symm
  · push Not at h
    obtain ⟨w, hwA, hne⟩ := h
    left
    refine ⟨oddPart σ w, ?_, ?_, hne⟩
    · exact A.smul_mem _ (A.sub_mem hwA (hinv w hwA))
    · exact DFunLike.congr_fun (comp_oddPart σ hσ) w

/-- LLV sign-character elimination (`products/README.md`, Step 3): if a
reflection action `U = s • T` on a multiplicity-one degree-4 summand fixes a
nonzero class `β` (whose `r`-slot alternating part vanishes for `4 < r`),
then `s = 1` and `U = T`. -/
theorem llv_sign_character_trivial {r : ℕ} (hr : 4 < r)
    (T U : W →ₗ[ℚ] W) (β : W) (hβ : β ≠ 0)
    (s : ℚ) (hscalar : ∀ u, U u = s • T u)
    (hfix₁ : T β = β) (hfix₂ : U β = β)
    (row : Fin r → Fin 4) (alt : W)
    (hswap : ∀ i j, i ≠ j → row i = row j → alt = -alt) :
    U = T ∧ alt = 0 :=
  ⟨OG10.sign_from_projection T U β hβ s hscalar hfix₁ hfix₂,
   OG10.row_cancellation hr row alt hswap⟩

end SignDichotomy

section TheoremTwoBridge
variable (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X] (p : ℕ)

/-- Theorem 2 bridge: combines motivic transfer `OG10Bridge.transfer` with
the row-cancellation generator theorem `OG10Bridge.products` for `2a + b < r`. -/
theorem theorem_two_bridge
    (Y : Base) [IsIntegral Y.left] [Smooth Y.hom] [Projective Y] (q : ℕ)
    {a b r : ℕ} (size : 2 * a + b < r)
    (i : H^(2*p)(X; ℚ) →ₗ[ℚ] H^(2*q)(Y; ℚ))
    (f : H^(2*q)(Y; ℚ) →ₗ[ℚ] H^(2*p)(X; ℚ))
    (hi : ∀ x ∈ Hdg^p(X; ℚ), i x ∈ Hdg^q(Y; ℚ))
    (split : ∀ x ∈ Hdg^p(X; ℚ), f (i x) = x)
    (hf : Preserves Y q X p f)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*q)(Y; ℚ)) (G : Set W)
    (gen : Hdg^q(Y; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap Y q z = map v) ∨
      ∃ (row : Fin r → Fin (2 * a + b)) (swap : Fin r → Fin r → W →ₗ[ℚ] W),
        VolumeImage Y q map v row swap) :
    HC X p :=
  transfer X p Y q i f hi split hf (products Y q size map G gen kinds)

/-- Multiplier-2 specialization (`r = 15`, `2a + b ≤ 14`). -/
theorem theorem_two_mult2 {a b : ℕ} (bound : 2 * a + b ≤ 14)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin 15 → Fin (2 * a + b)) (swap : Fin 15 → Fin 15 → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) :
    HC X p :=
  products X p ((OG10.product_ranges a b).1.mpr bound) map G gen kinds

/-- Multiplier-3 specialization (`r = 11`, `2a + b ≤ 10`). -/
theorem theorem_two_mult3 {a b : ℕ} (bound : 2 * a + b ≤ 10)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin 11 → Fin (2 * a + b)) (swap : Fin 11 → Fin 11 → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) :
    HC X p :=
  products X p ((OG10.product_ranges a b).2.1.mpr bound) map G gen kinds

/-- Multiplier-5 specialization (`r = 7`, `2a + b ≤ 6`). -/
theorem theorem_two_mult5 {a b : ℕ} (bound : 2 * a + b ≤ 6)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin 7 → Fin (2 * a + b)) (swap : Fin 7 → Fin 7 → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) :
    HC X p :=
  products X p ((OG10.product_ranges a b).2.2.mpr bound) map G gen kinds

end TheoremTwoBridge

section HilbertStaircase

/-- The `k`-th triangular number `k * (k + 1) / 2`. -/
def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Any finite set of `k` distinct positive integers has sum at least `triangular k`. -/
theorem distinct_pos_sum_ge_triangular (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    triangular s.card ≤ ∑ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero =>
    simp [triangular]
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    have hm : m ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 m := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hcard_le_m : k + 1 ≤ m := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have herase_card : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hm, hn]
      simp
    have hih := ih (s.erase m) (fun x hx => hpos x (Finset.mem_of_mem_erase hx)) herase_card
    have hsum : ∑ x ∈ s, x = m + ∑ x ∈ s.erase m, x := by
      rw [← Finset.add_sum_erase s _ hm]
    rw [hsum]
    have htri : triangular (k + 1) = triangular k + (k + 1) := by
      unfold triangular
      have heq : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [heq, Nat.add_mul_div_left _ _ (by omega)]
    rw [htri]
    omega

/-- If a set of distinct positive integers sums to strictly less than
`triangular (k + 1)`, then it has at most `k` elements. -/
theorem distinct_parts_le_of_sum_lt (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (k : ℕ) (hlt : ∑ x ∈ s, x < triangular (k + 1)) :
    s.card ≤ k := by
  by_contra h
  push Not at h
  have hmono : triangular (k + 1) ≤ triangular s.card := by
    unfold triangular
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  have hge := distinct_pos_sum_ge_triangular s hpos
  omega

/-- Single Hilbert scheme bound (`consequences.md`, §2): a partition of `m ≤ 65`
has fewer than 11 distinct part sizes. -/
theorem hilbert_single_65 (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hm : ∑ x ∈ s, x ≤ 65) : s.card < 11 := by
  have hlt : ∑ x ∈ s, x < triangular 11 := by
    have : triangular 11 = 66 := by decide
    omega
  exact Nat.lt_succ_of_le (distinct_parts_le_of_sum_lt s hpos 10 hlt)

/-- Two Hilbert schemes bound (`consequences.md`, §2): partitions of `m₁, m₂`
with `m₁ + m₂ ≤ 35` have fewer than 11 distinct (factor, part-size) blocks. -/
theorem hilbert_pair_35 (s₁ s₂ : Finset ℕ)
    (hpos₁ : ∀ x ∈ s₁, 0 < x) (hpos₂ : ∀ x ∈ s₂, 0 < x)
    (hm : (∑ x ∈ s₁, x) + (∑ x ∈ s₂, x) ≤ 35) :
    s₁.card + s₂.card < 11 := by
  by_contra h
  push Not at h
  have hge₁ := distinct_pos_sum_ge_triangular s₁ hpos₁
  have hge₂ := distinct_pos_sum_ge_triangular s₂ hpos₂
  have htri_sum : ∀ k₁ k₂ : ℕ, 11 ≤ k₁ + k₂ → 36 ≤ triangular k₁ + triangular k₂ := by
    intro k₁ k₂ hk
    have hkey : 36 ≤ k₁ * (k₁ + 1) / 2 + k₂ * (k₂ + 1) / 2 := by
      have hsum : 72 ≤ k₁ * (k₁ + 1) + k₂ * (k₂ + 1) := by
        have h1 : (11 : ℤ) ≤ (k₁ : ℤ) + (k₂ : ℤ) := by omega
        have h2 : (143 : ℤ) ≤ 2 * ((k₁ : ℤ) * ((k₁ + 1 : ℕ) : ℤ) + (k₂ : ℤ) * ((k₂ + 1 : ℕ) : ℤ)) := by
          push_cast
          nlinarith [sq_nonneg ((k₁ : ℤ) - (k₂ : ℤ))]
        exact_mod_cast (by omega :
          (72 : ℤ) ≤ (k₁ : ℤ) * ((k₁ + 1 : ℕ) : ℤ) + (k₂ : ℤ) * ((k₂ + 1 : ℕ) : ℤ))
      have hd1 : k₁ * (k₁ + 1) = 2 * (k₁ * (k₁ + 1) / 2) := by
        rcases Nat.even_or_odd k₁ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
          omega
        · have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
          omega
      have hd2 : k₂ * (k₂ + 1) = 2 * (k₂ * (k₂ + 1) / 2) := by
        rcases Nat.even_or_odd k₂ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have : (m + m) * (m + m + 1) = 2 * (m * (2 * m + 1)) := by ring
          omega
        · have : (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) := by ring
          omega
      omega
    exact hkey
  have := htri_sum s₁.card s₂.card h
  omega

/-- Hilbert-scheme product reduction: if the distinct-part bounds `k i` sum to
less than `r`, the alternating generator cancellation yields `HC X p`. -/
theorem theorem_hilbert_products
    (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X] (p : ℕ)
    {t r : ℕ} (k : Fin t → ℕ) (m : Fin t → ℕ)
    (s : Fin t → Finset ℕ)
    (hpos : ∀ i, ∀ x ∈ s i, 0 < x)
    (hsum : ∀ i, ∑ x ∈ s i, x ≤ m i)
    (hbound : ∀ i, m i < triangular (k i + 1))
    (hr : ∑ i, k i < r)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin r → Fin (∑ i, (s i).card))
        (swap : Fin r → Fin r → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) :
    HC X p := by
  have hle : ∑ i, (s i).card ≤ ∑ i, k i :=
    Finset.sum_le_sum fun i _ =>
      distinct_parts_le_of_sum_lt (s i) (hpos i) (k i) (lt_of_le_of_lt (hsum i) (hbound i))
  have hlt : ∑ i, (s i).card < r := lt_of_le_of_lt hle hr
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

end HilbertStaircase

end OG10Bridge
