import OG10.Orbits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Order three on the Fermat double plane, on the explicit affine
charts. These are point and differential calculations over ℂ. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1500000

def goodPencil (t : ℂ) : Prop := t ≠ 0 ∧ 4*t^6 ≠ 1

theorem pencil_one : goodPencil 1 := by norm_num [goodPencil]

def branchPoly (t : ℂ) (m : ℕ) : ℂ[X] := X^(2*m) + X^m + C (t^6)

/-- The same polynomial test works before and after the cubic quotient. -/
theorem branch_separable {t : ℂ} (ht : goodPencil t) (m : ℕ) (hm : 0 < m) :
    (branchPoly t m).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_cases hx : aeval x (branchPoly t m) = 0
  · right
    have root : (x^m)^2 + 1*x^m + t^6 = 0 := by
      simpa [branchPoly, Nat.mul_comm 2 m, pow_mul] using hx
    have nx : x ≠ 0 := by
      intro h
      rw [h, zero_pow hm.ne'] at root
      simp [ht.1] at root
    have nd : (1:ℂ)^2 - 4*t^6 ≠ 0 := by
      rw [one_pow, sub_ne_zero]
      exact ht.2.symm
    intro dz
    have hz : (2*(m:ℂ))*x^(2*m-1) + (m:ℂ)*x^(m-1) = 0 := by
      unfold branchPoly at dz
      rw [derivative_add, derivative_C, add_zero] at dz
      simpa [derivative_add, derivative_X_pow] using dz
    have hc : (m:ℂ) * x^m * (2*x^m+1) = 0 := by
      have h1 : x^(m-1)*x = x^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      have h2 : x^(2*m-1)*x = (x^m)^2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), Nat.mul_comm 2 m, pow_mul]
      linear_combination x*hz - 2*(m:ℂ)*h2 - (m:ℂ)*h1
    have nm : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact OG10.distinct_power_roots x 1 (t^6) m root nd
      ((mul_eq_zero.mp hc).resolve_left (mul_ne_zero nm (pow_ne_zero _ nx)))
  · exact Or.inl hx

def doublePlane (x y w : ℂ) : Prop := w^2 = x^6 + y^6 + 1
def onPencil (t x v : ℂ) : Prop := v^2 = x^12 + x^6 + t^6
def onQuotient (t u v : ℂ) : Prop := v^2 = u^4 + u^2 + t^6

theorem affine_pencil_iff (x y w : ℂ) (hx : x ≠ 0) :
    doublePlane x y w ↔ onPencil (x*y) x (x^3*w) := by
  unfold doublePlane onPencil
  rw [← mul_right_inj' (show x^6 ≠ 0 from pow_ne_zero _ hx)]
  ring_nf

theorem cubic_quotient_iff (t x v : ℂ) :
    onPencil t x v ↔ onQuotient t (x^3) v := by
  unfold onPencil onQuotient
  ring_nf

/-- An orbit, with the common fixed point x=0, v=t³ available on every
chart. Points are encoded by (x,v), with t fixed by the support. -/
abbrev OrbitPt := ℂ × ℂ
def orbitStep (ζ : ℂ) (p : OrbitPt) : OrbitPt := (ζ*p.1,p.2)
def orbitImage (p : OrbitPt) : OrbitPt := (p.1^3,p.2)
def orbitList (ζ : ℂ) (p : OrbitPt) : Fin 3 → OrbitPt :=
  fun i => (ζ^i.val * p.1,p.2)

theorem orbit_invariant {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p : OrbitPt) :
    orbitImage (orbitStep ζ p) = orbitImage p := by
  simp [orbitImage, orbitStep, mul_pow, hz.pow_eq_one]

theorem orbit_order {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p : OrbitPt) :
    orbitStep ζ (orbitStep ζ (orbitStep ζ p)) = p := by
  apply Prod.ext
  · change ζ*(ζ*(ζ*p.1)) = p.1
    rw [show ζ*(ζ*(ζ*p.1)) = ζ^3*p.1 by ring, hz.pow_eq_one, one_mul]
  · rfl

theorem orbit_injective {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p : OrbitPt)
    (hx : p.1 ≠ 0) : Function.Injective (orbitList ζ p) := by
  intro i j h
  have he : ζ^i.val * p.1 = ζ^j.val * p.1 := congrArg Prod.fst h
  exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx he))

theorem orbit_fiber {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p q : OrbitPt)
    (hx : p.1 ≠ 0) :
    orbitImage q = orbitImage p ↔ ∃ i : Fin 3, orbitList ζ p i = q := by
  constructor
  · intro h
    have he : q.1^3 = p.1^3 := congrArg Prod.fst h
    have hd : (q.1 / p.1)^3 = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hx)]
    obtain ⟨i, hi, hh⟩ := hz.eq_pow_of_pow_eq_one hd
    exact ⟨⟨i, hi⟩, Prod.ext ((eq_div_iff hx).mp hh)
      (by have hs := congrArg Prod.snd h.symm; exact hs)⟩
  · rintro ⟨i, rfl⟩
    refine Prod.ext ?_ rfl
    change (ζ^i.val * p.1)^3 = p.1^3
    rw [mul_pow, ← pow_mul, Nat.mul_comm i.val 3, pow_mul, hz.pow_eq_one, one_pow, one_mul]

theorem quotient_three_lifts {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {t u v : ℂ} (hu : u ≠ 0) (h : onQuotient t u v) :
    ∃ f : Fin 3 → OrbitPt, Function.Injective f ∧
      ∀ p : OrbitPt, (onPencil t p.1 p.2 ∧ orbitImage p = (u,v)) ↔ p ∈ Set.range f := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 3)
  have nx : x ≠ 0 := by intro e; subst x; simp [hu.symm] at hx
  refine ⟨orbitList ζ (x,v), orbit_injective hz _ nx, ?_⟩
  intro p
  have hi : orbitImage (x,v) = (u,v) := Prod.ext hx rfl
  change _ ↔ ∃ i, orbitList ζ (x,v) i = p
  rw [← orbit_fiber hz _ p nx, hi]
  refine and_iff_right_of_imp ?_
  intro eq
  rw [cubic_quotient_iff]
  change onQuotient t (orbitImage p).1 (orbitImage p).2
  rw [eq]
  exact h

theorem fixed_endpoint (t : ℂ) : onPencil t 0 (t^3) ∧ orbitStep (Complex.exp (2*Real.pi*Complex.I/3)) (0,t^3) = (0,t^3) := by
  constructor
  · unfold onPencil
    ring
  · simp [orbitStep]

/-- Pullback of du ∧ dt / v under (x,y) ↦ (x³,xy), evaluated on
arbitrary tangent vectors in the chart xw ≠ 0. -/
def bracket (a b : ℂ × ℂ) := a.1*b.2-a.2*b.1

def quotientChart (p : ℂ × ℂ) := (p.1^3,p.1*p.2)

theorem quotient_derivative (p a : ℂ × ℂ) :
    fderiv ℂ quotientChart p a = (3*p.1^2*a.1, p.1*a.2+p.2*a.1) := by
  let f := ContinuousLinearMap.fst ℂ ℂ ℂ
  let g := ContinuousLinearMap.snd ℂ ℂ ℂ
  have h := ((f.hasFDerivAt (x := p)).pow 3).prodMk
    ((f.hasFDerivAt (x := p)).mul (g.hasFDerivAt (x := p)))
  change fderiv ℂ (fun z => ((f z)^3,((⇑f) * (⇑g)) z)) p a = _
  rw [h.fderiv]
  simp [f, g, nsmul_eq_mul, smul_eq_mul]

theorem quotient_form (p a b : ℂ × ℂ) (w : ℂ) (hx : p.1 ≠ 0) (hw : w ≠ 0) :
    bracket (fderiv ℂ quotientChart p a) (fderiv ℂ quotientChart p b) / (p.1^3*w) =
      3 * (bracket a b / w) := by
  rw [quotient_derivative, quotient_derivative]
  unfold bracket
  dsimp
  field_simp
  ring

end OG10Bridge
