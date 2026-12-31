import OrbitThree

/-! Order five on the genus-five smooth pencil `XY = tZ²` of the double plane
`w² = X⁵Z + Y⁵Z + X³Y³ + Z⁶`: affine charts, separability, exact 5-element
orbit fibers, and the five-fold pullback of the holomorphic two-form. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1500000

def doublePlaneFive (x y w : ℂ) : Prop := w^2 = x^5 + y^5 + (x*y)^3 + 1
def onPencilFive (t x v : ℂ) : Prop := v^2 = x^5 * (x^10 + (t^3 + 1) * x^5 + t^5)
def onQuotientFive (t u v : ℂ) : Prop := v^2 = u * (u^2 + (t^3 + 1) * u + t^5)

theorem affine_pencil_five_iff (x y w : ℂ) (hx : x ≠ 0) :
    doublePlaneFive x y w ↔ onPencilFive (x*y) x (x^5*w) := by
  unfold doublePlaneFive onPencilFive
  rw [← mul_right_inj' (show x^10 ≠ 0 from pow_ne_zero _ hx)]
  ring_nf

theorem quintic_quotient_iff (t x v : ℂ) :
    onPencilFive t x v ↔ onQuotientFive t (x^5) v := by
  unfold onPencilFive onQuotientFive
  ring_nf

def goodPencilFive (t : ℂ) : Prop := t ≠ 0 ∧ (t^3 + 1)^2 ≠ 4 * t^5

theorem pencilFive_two : goodPencilFive 2 := by norm_num [goodPencilFive]

/-- Branch polynomial before (`m = 5`) and after (`m = 1`) the quintic quotient. -/
def branchPolyFive (t : ℂ) (m : ℕ) : ℂ[X] :=
  X * (X^(2*m) + C (t^3 + 1) * X^m + C (t^5))

theorem branchFive_separable {t : ℂ} (ht : goodPencilFive t) (m : ℕ) (hm : 0 < m) :
    (branchPolyFive t m).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : aeval x (branchPolyFive t m) = 0
  · right
    have hfact : x * (x^(2*m) + (t^3 + 1) * x^m + t^5) = 0 := by
      simpa [branchPolyFive] using hx
    intro dz
    have hderiv : (x^(2*m) + (t^3 + 1) * x^m + t^5) +
        x * ((2 * m : ℂ) * x^(2*m - 1) + (t^3 + 1) * (m : ℂ) * x^(m - 1)) = 0 := by
      unfold branchPolyFive at dz
      rw [derivative_mul, derivative_X, one_mul, derivative_add, derivative_C, add_zero,
        derivative_add, derivative_C_mul, derivative_X_pow, derivative_X_pow] at dz
      have : (x^(2*m) + (t^3 + 1) * x^m + t^5) +
          x * (((2 * m : ℕ) : ℂ) * x^(2*m - 1) + (t^3 + 1) * ((m : ℕ) : ℂ) * x^(m - 1)) = 0 := by
        simpa [mul_assoc] using dz
      exact_mod_cast this
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_pow (by omega : 2 * m ≠ 0), zero_pow hm.ne'] at hderiv
      simp [ht.1] at hderiv
    · have root : (x^m)^2 + (t^3 + 1) * x^m + t^5 = 0 := by
        have hq := (mul_eq_zero.mp hfact).resolve_left hx0
        simpa [Nat.mul_comm 2 m, pow_mul] using hq
      have h1 : x * x^(m - 1) = x^m := by rw [← pow_succ', Nat.sub_add_cancel hm]
      have h2 : x * x^(2*m - 1) = (x^m)^2 := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), Nat.mul_comm 2 m, pow_mul]
      have hc : (m : ℂ) * x^m * (2 * x^m + (t^3 + 1)) = 0 := by
        have hq0 : x^(2*m) + (t^3 + 1) * x^m + t^5 = 0 :=
          (mul_eq_zero.mp hfact).resolve_left hx0
        linear_combination hderiv - hq0 - 2 * (m : ℂ) * h2 - (t^3 + 1) * (m : ℂ) * h1
      have nm : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have nd : (t^3 + 1)^2 - 4 * t^5 ≠ 0 := sub_ne_zero.mpr ht.2
      exact OG10.distinct_power_roots x (t^3 + 1) (t^5) m root nd
        ((mul_eq_zero.mp hc).resolve_left (mul_ne_zero nm (pow_ne_zero _ hx0)))
  · exact Or.inl hx

def orbitFiveStep (ζ : ℂ) (p : OrbitPt) : OrbitPt := (ζ * p.1, p.2)
def orbitFiveImage (p : OrbitPt) : OrbitPt := (p.1^5, p.2)
def orbitFiveList (ζ : ℂ) (p : OrbitPt) : Fin 5 → OrbitPt :=
  fun i => (ζ^i.val * p.1, p.2)

theorem orbitFive_invariant {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5) (p : OrbitPt) :
    orbitFiveImage (orbitFiveStep ζ p) = orbitFiveImage p := by
  simp [orbitFiveImage, orbitFiveStep, mul_pow, hz.pow_eq_one]

theorem orbitFive_order {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5) (p : OrbitPt) :
    orbitFiveStep ζ (orbitFiveStep ζ (orbitFiveStep ζ (orbitFiveStep ζ (orbitFiveStep ζ p)))) = p := by
  apply Prod.ext
  · change ζ * (ζ * (ζ * (ζ * (ζ * p.1)))) = p.1
    rw [show ζ * (ζ * (ζ * (ζ * (ζ * p.1)))) = ζ^5 * p.1 by ring, hz.pow_eq_one, one_mul]
  · rfl

theorem orbitFive_injective {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5) (p : OrbitPt)
    (hx : p.1 ≠ 0) : Function.Injective (orbitFiveList ζ p) := by
  intro i j h
  have he : ζ^i.val * p.1 = ζ^j.val * p.1 := congrArg Prod.fst h
  exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx he))

theorem orbitFive_fiber {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5) (p q : OrbitPt)
    (hx : p.1 ≠ 0) :
    orbitFiveImage q = orbitFiveImage p ↔ ∃ i : Fin 5, orbitFiveList ζ p i = q := by
  constructor
  · intro h
    have he : q.1^5 = p.1^5 := congrArg Prod.fst h
    have hd : (q.1 / p.1)^5 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hx)]
    obtain ⟨i, hi, hh⟩ := hz.eq_pow_of_pow_eq_one hd
    exact ⟨⟨i, hi⟩, Prod.ext ((eq_div_iff hx).mp hh)
      (by have hs := congrArg Prod.snd h.symm; exact hs)⟩
  · rintro ⟨i, rfl⟩
    refine Prod.ext ?_ rfl
    change (ζ^i.val * p.1)^5 = p.1^5
    rw [mul_pow, ← pow_mul, Nat.mul_comm i.val 5, pow_mul, hz.pow_eq_one, one_pow, one_mul]

theorem quotientFive_five_lifts {ζ : ℂ} (hz : IsPrimitiveRoot ζ 5)
    {t u v : ℂ} (hu : u ≠ 0) (h : onQuotientFive t u v) :
    ∃ f : Fin 5 → OrbitPt, Function.Injective f ∧
      ∀ p : OrbitPt, (onPencilFive t p.1 p.2 ∧ orbitFiveImage p = (u, v)) ↔ p ∈ Set.range f := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 5)
  have nx : x ≠ 0 := by intro e; subst x; simp [hu.symm] at hx
  refine ⟨orbitFiveList ζ (x, v), orbitFive_injective hz _ nx, ?_⟩
  intro p
  have hi : orbitFiveImage (x, v) = (u, v) := Prod.ext hx rfl
  change _ ↔ ∃ i, orbitFiveList ζ (x, v) i = p
  rw [← orbitFive_fiber hz _ p nx, hi]
  refine and_iff_right_of_imp ?_
  intro eq
  rw [quintic_quotient_iff]
  change onQuotientFive t (orbitFiveImage p).1 (orbitFiveImage p).2
  rw [eq]
  exact h

/-- Pullback of `du ∧ dt / v` under `(x, y) ↦ (x⁵, xy)` on `xw ≠ 0`. -/
def quotientChartFive (p : ℂ × ℂ) : ℂ × ℂ := (p.1^5, p.1 * p.2)

theorem quotientFive_derivative (p a : ℂ × ℂ) :
    fderiv ℂ quotientChartFive p a = (5 * p.1^4 * a.1, p.1 * a.2 + p.2 * a.1) := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  have h := ((f.hasFDerivAt (x := p)).pow 5).prodMk
    ((f.hasFDerivAt (x := p)).mul (g.hasFDerivAt (x := p)))
  change fderiv ℂ (fun z => ((f z)^5, ((⇑f) * (⇑g)) z)) p a = _
  rw [h.fderiv]
  simp [f, g, nsmul_eq_mul, smul_eq_mul]

theorem quotientFive_form (p a b : ℂ × ℂ) (w : ℂ) (hx : p.1 ≠ 0) (hw : w ≠ 0) :
    bracket (fderiv ℂ quotientChartFive p a) (fderiv ℂ quotientChartFive p b) / (p.1^5 * w) =
      5 * (bracket a b / w) := by
  rw [quotientFive_derivative, quotientFive_derivative]
  unfold bracket
  dsimp
  field_simp
  ring

end OG10Bridge
