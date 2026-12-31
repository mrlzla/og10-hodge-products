import OrbitMultiplier
import OrbitIsometry

/-! A chart test for the central fiber. Evaluation of a holomorphic
two-form on one tangent pair suffices on a one-dimensional Hodge piece.
The four evaluation identities are the required geometric comparison. -/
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

open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

def periodPull (A : Marked T 2) (V : Variety) (f : V.toOver ⟶ (space A).toOver) :
    T →ₗ[ℚ] Even V 1 :=
  (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 2 f).hom.comp A.vector

theorem period_pull_pure (A : Marked T 2) (V : Variety)
    (f : V.toOver ⟶ (space A).toOver) (P : PeriodFrame T n) (pa : HasPeriod P A) :
    periodValue P V (periodPull A V f) ∈ V.pureBettiSubspace 2 0 := by
  have ha : periodValue P (space A) A.vector ∈ (space A).pureBettiSubspace 2 0 := by
    rw [pa]
    exact Submodule.subset_span (Set.mem_singleton _)
  change surfacePeriod V P.coeff (fun i => pullQ f 1 (A.vector (P.basis i))) ∈ _
  rw [surfacePeriod_pull]
  exact complexBettiPullback_mem_pureBettiSubspace f 2 0 ha

theorem evaluate_line {W : Type} [AddCommGroup W] [Module ℂ W]
    (L : Submodule ℂ W) (dim : Module.finrank ℂ L = 1) (ev : W →ₗ[ℂ] ℂ)
    {x y : W} (hx : x ∈ L) (hy : y ∈ L) (nx : ev x ≠ 0)
    (a : ℂ) (he : ev y = a * ev x) : y = a • x := by
  have xne : (⟨x,hx⟩ : L) ≠ 0 := by
    intro h
    apply nx
    have h' : x = 0 := congrArg Subtype.val h
    rw [h',map_zero]
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ xne).mp dim ⟨y,hy⟩
  have e : r • x = y := congrArg Subtype.val hr
  rw [← e,map_smul,smul_eq_mul] at he
  rw [← e,mul_right_cancel₀ nx he]

/-- At one point in the unramified chart compare the two source pullbacks
and the lift and quotient pullbacks on the common resolution. The linear
functionals are only constrained on the holomorphic lines. -/
structure OrbitReadout (A F : Marked T 2) (R : Variety) (P : PeriodFrame T n)
    (s : (space A).toOver ⟶ (space A).toOver)
    (π : R.toOver ⟶ (space A).toOver) (q : R.toOver ⟶ (space F).toOver) where
  ζ : ℂ
  primitive : IsPrimitiveRoot ζ 3
  p : ℂ × ℂ
  w : ℂ
  onSurface : doublePlane p.1 p.2 w
  good : goodPencil (p.1*p.2)
  hw : w ≠ 0
  a : ℂ × ℂ
  b : ℂ × ℂ
  tangent : bracket a b ≠ 0
  src : HasPeriod P A
  dst : HasPeriod P F
  dimS : Module.finrank ℂ ((space A).pureBettiSubspace 2 0) = 1
  dimR : Module.finrank ℂ (R.pureBettiSubspace 2 0) = 1
  evS : (space A).complexCohomology 2 →ₗ[ℂ] ℂ
  evR : R.complexCohomology 2 →ₗ[ℂ] ℂ
  source : evS (periodValue P (space A) A.vector) = bracket a b / w
  step : evS (periodValue P (space A) (periodPull A (space A) s)) =
    bracket (ζ*a.1,ζ⁻¹*a.2) (ζ*b.1,ζ⁻¹*b.2) / w
  lift : evR (periodValue P R (periodPull A R π)) = bracket a b / w
  quotient : evR (periodValue P R (periodPull F R q)) =
    bracket (fderiv ℂ quotientChart p a) (fderiv ℂ quotientChart p b) / (p.1^3*w)

variable {A F : Marked T 2} {R : Variety} {P : PeriodFrame T n}
variable {s : (space A).toOver ⟶ (space A).toOver}
  {π : R.toOver ⟶ (space A).toOver} {q : R.toOver ⟶ (space F).toOver}

theorem chart_invariant (H : OrbitReadout A F R P s π q) (x : T) :
    pullQ s 1 (A.vector x) = A.vector x := by
  apply invariant_marked A P s _ x
  have hm : periodValue P (space A) A.vector ∈ (space A).pureBettiSubspace 2 0 := by
    rw [H.src]
    exact Submodule.subset_span (Set.mem_singleton _)
  have he := evaluate_line _ H.dimS H.evS hm (period_pull_pure A (space A) s P H.src)
    (by rw [H.source]; exact div_ne_zero H.tangent H.hw) 1 (by
      rw [H.step, H.source, one_mul, (chart_symplectic H.primitive H.p.1 H.p.2 H.w H.a H.b).2.2])
  exact he.trans (one_smul _ _)

theorem chart_pull_three (H : OrbitReadout A F R P s π q) (x : T) :
    pullQ q 1 (F.vector x) = pullQ π 1 ((3:ℚ) • A.vector x) := by
  have hx : H.p.1 ≠ 0 := left_ne_zero_of_mul H.good.1
  have he := evaluate_line _ H.dimR H.evR (period_pull_pure A R π P H.src)
    (period_pull_pure F R q P H.dst)
    (by rw [H.lift]; exact div_ne_zero H.tangent H.hw) 3 (by
      rw [H.quotient, H.lift, quotient_form H.p H.a H.b H.w hx H.hw])
  have hs : periodValue P R ((3:ℚ) • periodPull A R π) =
      (3:ℂ) • periodValue P R (periodPull A R π) := by
    have h := surfacePeriod_scale (F := R) P.coeff (fun i => periodPull A R π (P.basis i)) 3
    rw [map_ofNat] at h
    exact h
  have eq := LinearMap.congr_fun (period_detects P R _ _ (he.trans hs.symm)) x
  have hlin : pullQ π 1 ((3:ℚ) • A.vector x) = (3:ℚ) • pullQ π 1 (A.vector x) := by
    simp [pullQ]
  rw [hlin]
  exact eq

end OG10Bridge
