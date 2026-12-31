import OrbitThree

/-! Order two on the Fermat double plane (reducible pencil, quadratic quotient,
two-form pullback) and the truncated Mukai ring inverse-twist B-field
cancellation identity from Lemma `kernel`. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1500000

/-- The order-two symplectic involution `[x : y : 1 : w] ↦ [-x : -y : 1 : w]`. -/
def orderTwoStep (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ := (-p.1, -p.2.1, p.2.2)

theorem orderTwo_involution (p : ℂ × ℂ × ℂ) :
    orderTwoStep (orderTwoStep p) = p := by
  simp [orderTwoStep]

theorem orderTwo_preserves_doublePlane (x y w : ℂ) :
    doublePlane x y w → doublePlane (-x) (-y) w := by
  unfold doublePlane
  intro h
  rw [h]
  ring

/-- Moving component `y = μ x` of the reducible pencil `Z(λX + μY) = 0`. -/
def onPencilTwo (μ x w : ℂ) : Prop := w^2 = (1 + μ^6) * x^6 + 1

def onQuotientTwo (μ u w : ℂ) : Prop := w^2 = (1 + μ^6) * u^3 + 1

theorem affine_pencil_two_iff (x μ w : ℂ) :
    doublePlane x (μ * x) w ↔ onPencilTwo μ x w := by
  unfold doublePlane onPencilTwo
  ring_nf

theorem quadratic_quotient_iff (μ x w : ℂ) :
    onPencilTwo μ x w ↔ onQuotientTwo μ (x^2) w := by
  unfold onPencilTwo onQuotientTwo
  ring_nf

def goodPencilTwo (μ : ℂ) : Prop := 1 + μ^6 ≠ 0

theorem pencilTwo_zero : goodPencilTwo 0 := by norm_num [goodPencilTwo]

/-- Branch polynomial before (`m = 2`) and after (`m = 1`) the quadratic quotient. -/
def branchPolyTwo (μ : ℂ) (m : ℕ) : ℂ[X] := C (1 + μ^6) * X^(3*m) + 1

theorem branchTwo_separable {μ : ℂ} (hμ : goodPencilTwo μ) (m : ℕ) (hm : 0 < m) :
    (branchPolyTwo μ m).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : aeval x (branchPolyTwo μ m) = 0
  · right
    have root : (1 + μ^6) * x^(3*m) + 1 = 0 := by
      simpa [branchPolyTwo] using hx
    have nx : x ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega : 3 * m ≠ 0)] at root
      norm_num at root
    intro dz
    have hz : (1 + μ^6) * (3 * m : ℂ) * x^(3*m - 1) = 0 := by
      unfold branchPolyTwo at dz
      rw [derivative_add, derivative_one, add_zero, derivative_C_mul, derivative_X_pow] at dz
      have : (1 + μ^6) * ((3 * m : ℕ) : ℂ) * x^(3*m - 1) = 0 := by
        simpa [mul_assoc] using dz
      exact_mod_cast this
    have nm : (3 * m : ℂ) ≠ 0 := by
      have : (3 * m : ℕ) ≠ 0 := by omega
      exact_mod_cast this
    exact (mul_ne_zero (mul_ne_zero hμ nm) (pow_ne_zero _ nx)) hz
  · exact Or.inl hx

/-- Points on the moving component `B_μ`, encoded by `(x, w)`. -/
def orbitTwoImage (p : OrbitPt) : OrbitPt := (p.1^2, p.2)

theorem orbitTwo_two_lifts {μ u w : ℂ} (hu : u ≠ 0) (h : onQuotientTwo μ u w) :
    ∃ x : ℂ, x ≠ -x ∧
      ∀ p : OrbitPt, (onPencilTwo μ p.1 p.2 ∧ orbitTwoImage p = (u, w)) ↔
        p = (x, w) ∨ p = (-x, w) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have nx : x ≠ 0 := by intro e; subst x; simp [hu.symm] at hx
  refine ⟨x, ?_, ?_⟩
  · intro heq
    apply nx
    linear_combination heq / 2
  · intro p
    constructor
    · rintro ⟨_, hi⟩
      have h1 : p.1^2 = x^2 := (congrArg Prod.fst hi).trans hx.symm
      have h2 : p.2 = w := congrArg Prod.snd hi
      have hfac : (p.1 - x) * (p.1 + x) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with hl | hr
      · left; exact Prod.ext (sub_eq_zero.mp hl) h2
      · right; exact Prod.ext (eq_neg_of_add_eq_zero_left hr) h2
    · rintro (rfl | rfl)
      · refine ⟨(quadratic_quotient_iff μ x w).mpr (by simpa [hx] using h), ?_⟩
        exact Prod.ext hx rfl
      · refine ⟨(quadratic_quotient_iff μ (-x) w).mpr (by simpa [hx] using h), ?_⟩
        exact Prod.ext (by change (-x)^2 = u; simpa using hx) rfl

/-- Pullback of `du ∧ dμ / w` under `(x, y) ↦ (x², y/x)` on `x ≠ 0`. -/
def quotientChartTwo (p : ℂ × ℂ) : ℂ × ℂ := (p.1^2, p.2 / p.1)

theorem quotientTwo_derivative (p a : ℂ × ℂ) (hx : p.1 ≠ 0) :
    fderiv ℂ quotientChartTwo p a = (2 * p.1 * a.1, (a.2 * p.1 - p.2 * a.1) / p.1^2) := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hf := f.hasFDerivAt (x := p)
  have hg := g.hasFDerivAt (x := p)
  have hinv := (hasDerivAt_inv hx).comp_hasFDerivAt p hf
  have h := (hf.pow 2).prodMk (hg.mul hinv)
  have hd : HasFDerivAt quotientChartTwo
      (((2 • f p ^ (2 - 1)) • f).prod (g p • -(p.1 ^ 2)⁻¹ • f + ((fun y : ℂ => y⁻¹) ∘ Prod.fst) p • g)) p := by
    convert h using 1
    funext z
    simp [quotientChartTwo, f, g, div_eq_mul_inv]
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp [f]
  · change p.2 * (-(p.1^2)⁻¹ * a.1) + p.1⁻¹ * a.2 = (a.2 * p.1 - p.2 * a.1) / p.1^2
    field_simp [hx]
    ring

theorem quotientTwo_form (p a b : ℂ × ℂ) (w : ℂ) (hx : p.1 ≠ 0) (hw : w ≠ 0) :
    bracket (fderiv ℂ quotientChartTwo p a) (fderiv ℂ quotientChartTwo p b) / w =
      2 * (bracket a b / w) := by
  rw [quotientTwo_derivative p a hx, quotientTwo_derivative p b hx]
  unfold bracket
  dsimp
  field_simp
  ring

/-! Truncated K3 Mukai cohomology ring and inverse-twist B-field cancellation. -/

/-- Element `(r, c, s) ∈ H⁰(S', ℚ) ⊕ H²(S', ℚ) ⊕ H⁴(S', ℚ)`. -/
@[ext]
structure MukaiVec (M : Type*) where
  r : ℚ
  c : M
  s : ℚ

section MukaiTwist
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def mukaiMul (q : LinearMap.BilinForm ℚ M) (x y : MukaiVec M) : MukaiVec M :=
  ⟨x.r * y.r, x.r • y.c + y.r • x.c, x.r * y.s + x.s * y.r + q x.c y.c⟩

def mukaiDual (x : MukaiVec M) : MukaiVec M := ⟨x.r, -x.c, x.s⟩

def expB (q : LinearMap.BilinForm ℚ M) (B : M) : MukaiVec M := ⟨1, B, q B B / 2⟩

theorem expB_mul_neg (q : LinearMap.BilinForm ℚ M) (B : M) :
    mukaiMul q (expB q B) (expB q (-B)) = ⟨1, 0, 0⟩ := by
  ext
  · simp [mukaiMul, expB]
  · simp [mukaiMul, expB]
  · simp only [mukaiMul, expB, map_neg, LinearMap.neg_apply, one_mul, mul_one]
    ring

theorem mukaiDual_expB_pure (q : LinearMap.BilinForm ℚ M) (B u : M) :
    mukaiDual (mukaiMul q (expB q B) ⟨0, u, 0⟩) =
      mukaiMul q (expB q (-B)) ⟨0, -u, 0⟩ := by
  ext
  · simp [mukaiDual, mukaiMul, expB]
  · simp [mukaiDual, mukaiMul, expB]
  · simp [mukaiDual, mukaiMul, expB]

/-- Algebraic core of Lemma `kernel`: twisting a `B`-twisted quasi-universal
character `chE = e^B (e₀, e₁, e₂)` by `ch^{-B}(P₀^∨) = e^{-B}(r₀, D₀, q₀)` with
`D₀ ⟂ u` cancels the rational `B`-field on every degree-two input `u`. -/
theorem inverse_twist_cancellation (q : LinearMap.BilinForm ℚ M) (hq : q.IsSymm)
    (u B D0 e1 : M) (r0 q0 e0 e2 : ℚ) (hperp : q D0 u = 0) :
    let chE := mukaiMul q (expB q B) ⟨e0, e1, e2⟩
    let chG := mukaiMul q (mukaiMul q (expB q (-B)) ⟨r0, D0, q0⟩) chE
    (mukaiMul q ⟨0, -u, 0⟩ chG).s =
      r0 * (mukaiMul q (mukaiDual (mukaiMul q (expB q B) ⟨0, u, 0⟩)) chE).s := by
  dsimp only
  have huD0 : q u D0 = 0 := by rw [hq.eq u D0]; exact hperp
  have hBu : q B u = q u B := hq.eq B u
  simp only [mukaiMul, mukaiDual, expB, map_add, map_neg, map_smul,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul, one_mul, zero_mul, mul_zero, zero_smul, one_smul,
    add_zero, zero_add, huD0, hBu]
  ring

end MukaiTwist

end OG10Bridge
