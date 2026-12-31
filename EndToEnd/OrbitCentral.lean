import OrbitEvaluation
import ChartTransfer

/-! Evaluation-based construction of the numerical central certificate.
The class used is the explicit graph kernel. To apply it to a moduli
family one must still identify the central restriction pairing. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.Cycles.Functoriality
open CategoryTheory.Limits CartesianMonoidalCategory
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false


theorem concrete_orbit_chart :
    ∃ (ζ w : ℂ) (p a b : ℂ × ℂ), IsPrimitiveRoot ζ 3 ∧
      doublePlane p.1 p.2 w ∧ goodPencil (p.1*p.2) ∧ w ≠ 0 ∧ bracket a b ≠ 0 ∧
      onQuotient (p.1*p.2) (p.1^3) (p.1^3*w) ∧
      bracket (fderiv ℂ quotientChart p a) (fderiv ℂ quotientChart p b) / (p.1^3*w) =
        3 * (bracket a b / w) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (3:ℂ) (by decide : 0 < 2)
  have hn : w ≠ 0 := by intro e; subst w; norm_num at hw
  refine ⟨_, w, (1,1), (1,0), (0,1), Complex.isPrimitiveRoot_exp 3 (by decide),
    ?_, ?_, hn, ?_, ?_, quotient_form _ _ _ _ one_ne_zero hn⟩
  · norm_num [doublePlane, hw]
  · simpa using pencil_one
  · norm_num [bracket]
  · norm_num [onQuotient, hw]

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

theorem nonisotropic_marked [Nontrivial T] (A : Marked T 2) (norm : CupNormalized A) :
    ∃ x : T, squareTwo (space A) A.dim (A.vector x) ≠ 0 := by
  by_contra! h
  have hh (x : T) : A.q x x = 0 := (norm x x).symm.trans (h x)
  obtain ⟨x,hx⟩ := exists_ne (0 : T)
  apply hx
  apply A.nd.1
  intro y
  have he := hh (x+y)
  rw [map_add A.q, LinearMap.add_apply, map_add, map_add, A.symm.eq y x, hh x, hh y] at he
  linarith

variable {A F : Marked T 2} {R : Variety} {P : PeriodFrame T n}
variable {s : (space A).toOver ⟶ (space A).toOver}
  {π : R.toOver ⟶ (space A).toOver} {q : R.toOver ⟶ (space F).toOver}

/-- The normalized graph cycle and the pullback of the quotient
period agree on the entire marked space, with no supplied equality of
rational operators. -/
theorem orbit_period_match (H : OrbitReadout A F R P s π q)
    (ha : CurveMark A) (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (D E : Even (space A) 1) (hd : D ∈ (space A).geometricAlgebraicClasses 1) (x : T) :
    pullQ q 1 (F.vector x) = pullQ π 1 (actionFour (space A) A.dim (A.vector x)
      (orbitFour (space A) A.dim s (e ≫ p) D E)) := by
  rw [chart_pull_three H, @orbitFour_action (space A) A.dim A.connected s Z hz e p
    D E (A.vector x) hd ((ha _).mpr ⟨x,rfl⟩) (chart_invariant H x)]

theorem central_from_readout [Nontrivial T] (H : OrbitReadout A F R P s π q)
    (ha : CurveMark A) (hf : CurveMark F) (norm : CupNormalized A)
    (hr : R.complexDimension = 2) (sep : SeparatesDivisors R)
    (degπ : DegreeOnUnit π (hr.trans A.dim.symm) 1)
    (degq : DegreeOnUnit q (hr.trans F.dim.symm) 3)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (D E : Even (space A) 1) (hd : D ∈ (space A).geometricAlgebraicClasses 1)
    (he : E ∈ (space A).geometricAlgebraicClasses 1) :
    ∃ (C : CentralThree) (z : RatCycle (pairV (space A) (space A)) 2) (x : T),
      (pairV (space A) (space A)).geometricCycleClassMap 2 z =
        orbitFour (space A) A.dim s (e ≫ p) D E ∧
      squareTwo C.S C.hs C.x = squareTwo (space A) A.dim (A.vector x) ∧
      squareTwo C.F C.hf C.y = squareTwo (space F) F.dim (F.vector x) := by
  obtain ⟨x,hx⟩ := nonisotropic_marked A norm
  obtain ⟨z,hz'⟩ := orbitFour_cycle (space A) A.dim s (e ≫ p) D E hd he
  let c := (pairV (space A) (space A)).geometricCycleClassMap 2 z
  have hc : c = orbitFour (space A) A.dim s (e ≫ p) D E := hz'
  have cmp := orbit_period_match H ha Z hz e p D E hd x
  let C : CentralThree := {
    S := space A, F := space F, R := R, hs := A.dim, hf := F.dim, hr := hr
    connected := A.connected, σ := s, π := π, q := q
    birational_degree := degπ, quotient_degree := degq
    point := Z, hpoint := hz, e := e, P := p, D := D, E := E, divisor := hd
    x := A.vector x, trans := (ha _).mpr ⟨x,rfl⟩
    invariant := chart_invariant H x, nonisotropic := hx
    ρ := 1, nonzero := one_ne_zero, ch := c
    leading := by rw [one_smul, hc, sub_self]; exact Submodule.zero_mem _
    y := F.vector x, fixedTrans := (hf _).mpr ⟨x,rfl⟩, separates := sep
    comparison := by
      rw [inv_one, one_smul, hc, cmp, sub_self]
      exact Submodule.zero_mem _
  }
  exact ⟨C,z,x,hz',rfl,rfl⟩

end OG10Bridge
