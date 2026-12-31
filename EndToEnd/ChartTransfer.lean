import PeriodQuadric
import MovingThree

/-! Conditional chart transfer. A local period calculation at the
central fiber fixes the proportionality for the whole chart. -/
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

open Filter Topology

/-- The two open conditions can be imposed on a chart and its conjugate.
An application must construct the chart and the two flat forms. -/
structure QuadricChart (L : Type) [AddCommGroup L] [Module ℚ L]
    (Q B : LinearMap.BilinForm ℚ L) where
  W : Type
  [add : AddCommGroup W]
  [modC : Module ℂ W]
  [modRat : Module ℚ W]
  [tower : IsScalarTower ℚ ℂ W]
  [top : TopologicalSpace W]
  [group : IsTopologicalAddGroup W]
  [scalar : ContinuousSMul ℂ W]
  incl : L →ₗ[ℚ] W
  q : LinearMap.BilinForm ℂ W
  r : LinearMap.BilinForm ℂ W
  form : ∀ x y, q (incl x) (incl y) = (Q x y : ℂ)
  restriction : ∀ x y, r (incl x) (incl y) = (B x y : ℂ)
  e : W
  f : W
  hyperbolic : HyperbolicFrame q e f
  sym : r.IsSymm
  nearE : ∀ᶠ w in 𝓝 e, q w w = 0 → r w w = 0
  nearF : ∀ᶠ w in 𝓝 f, q w w = 0 → r w w = 0

attribute [instance] QuadricChart.add QuadricChart.modC QuadricChart.modRat QuadricChart.tower
  QuadricChart.top QuadricChart.group QuadricChart.scalar

variable {L : Type} [AddCommGroup L] [Module ℚ L]
variable {Q B : LinearMap.BilinForm ℚ L}

theorem chart_ratio (D : QuadricChart L Q B) (x y : L) :
    (B x y : ℂ) = D.r D.e D.f * (Q x y : ℂ) := by
  have h := D.hyperbolic
  have h' : HyperbolicFrame D.q D.f D.e :=
    ⟨h.sym, h.ff, h.ee, (h.sym.eq D.f D.e).trans h.ef⟩
  rw [← D.form, ← D.restriction]
  exact null_germs_proportional h D.sym (germ_from_neighborhood h D.nearE)
    (germ_from_neighborhood h' D.nearF) _ _

theorem chart_multiplier_three (D : QuadricChart L Q B) (C : CentralThree)
    (v : L) (hq : Q v v = squareTwo C.S C.hs C.x) (hb : B v v = squareTwo C.F C.hf C.y)
    (x y : L) : B x y = 3 * Q x y := by
  have he : B v v = 3 * Q v v := by rw [hq, hb, central_square_three]
  have hv : (Q v v : ℂ) ≠ 0 := by exact_mod_cast (show Q v v ≠ 0 by rw [hq]; exact C.nonisotropic)
  have hc : D.r D.e D.f = 3 := by
    apply mul_right_cancel₀ hv
    rw [← chart_ratio D v v, he]
    push_cast
    rfl
  have h := chart_ratio D x y
  rw [hc] at h
  exact_mod_cast h

variable {T : Type} [AddCommGroup T] [Module ℚ T] {C : CentralThree}
variable {A F : Marked T 2} {n : ℕ}

/-- The seed vector need not stay transcendental. Only its two scalar
integrals are used to calibrate the common rational forms. -/
structure ChartData (C : CentralThree) (A F : Marked T 2) where
  X : Variety
  connected : NativeConnected X
  ten : X.complexDimension = 10
  R : Variety
  j : R.toOver ⟶ X.toOver
  b : R.toOver ⟶ (space F).toOver
  hd : R.complexDimension = (space F).complexDimension
  degree : DegreeOnUnit b hd 1
  exceptional : ExceptionalDivisors b hd
  a : KernelClass (space A) X
  geometric : GeometricClass A X a
  V : Type
  [add : AddCommGroup V]
  [modQ : Module ℚ V]
  q : LinearMap.BilinForm ℚ V
  r : LinearMap.BilinForm ℚ V
  chart : QuadricChart V q r
  v : V
  seedQ : q v v = squareTwo C.S C.hs C.x
  seedB : r v v = squareTwo C.F C.hf C.y
  place : T →ₗ[ℚ] V
  source : ∀ x y, q (place x) (place y) = A.q x y
  restriction : ∀ x y, r (place x) (place y) =
    testQ R 2 1 (by have hr := hd.trans F.dim; omega)
      (restrictedClass A X R j a x) (restrictedClass A X R j a y)

attribute [instance] ChartData.add ChartData.modQ

def moving_from_chart (H : ChartData C A F) : MovingThree C A F where
  X := H.X
  connected := H.connected
  ten := H.ten
  R := H.R
  j := H.j
  b := H.b
  hd := H.hd
  degree := H.degree
  exceptional := H.exceptional
  a := H.a
  geometric := H.geometric
  transport := {
    W := H.V
    Q := H.q
    B := H.r
    c := 3
    proportional := chart_multiplier_three H.chart C H.v H.seedQ H.seedB
    v := H.v
    seedQ := H.seedQ
    seedB := H.seedB
    place := H.place
    source := H.source
    restrict := H.restriction
  }

theorem composite_three_from_chart [Nontrivial T] {K3 : Marked T 2 → Prop}
    {S : Marked T 2} (D : SurfacePlacement K3 S 3 n)
    (H : ChartData C D.A D.F) (gen : ScalarLine D.frame D.F) : CompositeTest D :=
  composite_three_from_flat D (moving_from_chart H) gen

theorem theorem_one_three_chart [FiniteDimensional ℚ T] [Nontrivial T]
    (H : ChartData C A F) (ha : CurveMark A) (hf : CurveMark F) (norm : CupNormalized F)
    (P : PeriodFrame T n) (pa : HasPeriod P A)
    (line : Module.finrank ℂ ((space F).pureBettiSubspace 2 0) = 1)
    (S₁ S₂ : Marked T 2) (u : OG10.Operator T)
    (hu : OG10.Sim S₁.q A.q 1 u) (pu : PeriodCompatible S₁ A u)
    (compare : IsometryInput S₁ A) (finish : IsometryInput F S₂)
    (L : OG10.Operator T) (sim : OG10.Sim S₁.q S₂.q 3 L) (period : PeriodCompatible S₁ S₂ L) :
    Realized S₁ S₂ L :=
  theorem_one_three_flat (moving_from_chart H) ha hf norm P pa line S₁ S₂ u hu pu
    compare finish L sim period

end OG10Bridge
