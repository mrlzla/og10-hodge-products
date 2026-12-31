import OrbitIsometry
import OrbitTransport
import NonzeroTest

/-! Transport the scalar, then construct the isometry to be given to the
K3 comparison theorem. The period of F need not be pre-aligned with A.
There is no uniform seed or composite-period equality among the inputs. -/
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


variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

structure MovingThree (C : CentralThree) (A F : Marked T 2) where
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
  transport : FlatRestriction C A X R j a (hd.trans F.dim)

variable {C : CentralThree} {A F : Marked T 2}

def movingMap (M : MovingThree C A F) :=
  throughOn A M.X F M.R M.j M.b M.hd M.a

theorem moving_pairing (M : MovingThree C A F) (ha : CurveMark A) (x y : T) :
    testQ (space F) 2 1 (by have h : (space F).complexDimension = 2 := F.dim; omega)
      (movingMap M x) (movingMap M y) = 3 * A.q x y := by
  have hr := M.hd.trans F.dim
  have ht := restricted_transcendental A ha M.X M.R M.j
    (by have := M.ten; omega) (by omega) M.a M.geometric y
  exact (resolve_pairing M.b hr F.dim M.degree M.exceptional
    (restrictedClass A M.X M.R M.j M.a x) _ ht).trans
      (flat_multiplier C A M.X M.R M.j M.a hr M.transport x y)

theorem moving_cycle (M : MovingThree C A F) :
    ∃ z : KernelCycle (space A) (space F), kernelOn A F (kernelClass _ _ z) = movingMap M := by
  obtain ⟨z,hz⟩ := geometricClass_cycle A M.X M.a M.geometric
  have hf : 1 ≤ (space F).complexDimension := F.dim.symm ▸ (by decide : 1 ≤ 2)
  obtain ⟨w, hw⟩ := @compose_H2_cycles (space A) M.X (space F) A.connected M.connected
    F.connected (by have := M.ten; omega) hf z (resolvedKernel M.j M.b M.hd)
  refine ⟨w, ?_⟩
  apply LinearMap.ext
  intro x
  have h := hw (A.vector x)
  rw [hz] at h
  exact h.trans (resolvedKernel_action M.j M.b M.hd hf _)

/-- We need the actual normalization of the form on the fixed surface.
It is not automatic for the abstract Marked type. -/
def CupNormalized (F : Marked T 2) : Prop :=
  ∀ x y, testQ (space F) 2 1 (by have h : (space F).complexDimension = 2 := F.dim; omega)
    (F.vector x) (F.vector y) = F.q x y

theorem moving_isometry [FiniteDimensional ℚ T] (M : MovingThree C A F)
    (ha : CurveMark A) (hf : CurveMark F) (norm : CupNormalized F) :
    ∃ f : OG10.Operator T, OG10.Sim A.q F.q 3 f ∧ Realized A F f := by
  obtain ⟨z,hz⟩ := moving_cycle M
  obtain ⟨g, hg⟩ := F.vector.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (marking_injective F))
  let f := g.comp (movingMap M)
  have he (x : T) : F.vector (f x) = movingMap M x := by
    have mem : movingMap M x ∈ LinearMap.range F.vector := by
      rw [← hz]
      apply (hf _).mp
      exact kernel_preserves_curve_annihilator (A.dim.symm ▸ (by decide : 1 ≤ 2))
        (kernelClass (space A) (space F) z) ⟨z,rfl⟩ _ ((ha _).mpr ⟨x,rfl⟩)
    obtain ⟨y,hy⟩ := mem
    change F.vector (g (movingMap M x)) = _
    rw [← hy]
    exact congrArg F.vector (LinearMap.congr_fun hg y)
  have hs (x y : T) : F.q (f x) (f y) = 3 * A.q x y := by
    rw [← norm, he, he]
    exact moving_pairing M ha x y
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    apply A.nd.1
    intro y
    have e := hs x y
    rw [h, map_zero, LinearMap.zero_apply] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num)
  let e := LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e, hs, z, ?_⟩
  intro x
  exact (LinearMap.congr_fun hz x).trans (he x).symm

/-- On aligned periods with scalar rational stabilizer this actually
supplies the former CompositeTest, including its normalization. -/
theorem composite_three_from_flat [Nontrivial T] {K3 : Marked T 2 → Prop}
    {S : Marked T 2} (D : SurfacePlacement K3 S 3 n)
    (M : MovingThree C D.A D.F) (gen : ScalarLine D.frame D.F) : CompositeTest D := by
  apply composite_of_nonzero D gen
  obtain ⟨x,hx⟩ := exists_ne (0 : T)
  refine ⟨M.X,M.connected,M.ten,M.R,M.j,M.b,M.hd,M.a,M.geometric,x,?_⟩
  intro h
  change movingMap M x = 0 at h
  apply hx
  apply D.A.nd.1
  intro y
  have e := moving_pairing M D.modCurves x y
  rw [h] at e
  have hz : (3:ℚ) * D.A.q x y = 0 := e.symm.trans (by
    unfold testQ IntersectionTheory.ProjectionFormula.Cohomology.Construction.pairing
    rw [map_zero, LinearMap.zero_apply, map_zero])
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- A second route does not need a scalar endomorphism hypothesis. It
constructs the intermediate similarity and corrects it on the target.
The two actual K3 isometry inputs remain explicit. -/
theorem theorem_one_three_flat [FiniteDimensional ℚ T] [Nontrivial T]
    (M : MovingThree C A F) (ha : CurveMark A) (hf : CurveMark F) (norm : CupNormalized F)
    (P : PeriodFrame T n) (pa : HasPeriod P A)
    (line : Module.finrank ℂ ((space F).pureBettiSubspace 2 0) = 1)
    (S₁ S₂ : Marked T 2) (u : OG10.Operator T)
    (hu : OG10.Sim S₁.q A.q 1 u) (pu : PeriodCompatible S₁ A u)
    (compare : IsometryInput S₁ A) (finish : IsometryInput F S₂)
    (L : OG10.Operator T) (sim : OG10.Sim S₁.q S₂.q 3 L) (period : PeriodCompatible S₁ S₂ L) :
    Realized S₁ S₂ L := by
  obtain ⟨f,hs,hz⟩ := moving_isometry M ha hf norm
  have pf := realized_period_iff A F P pa line f hz
  have hc : OG10.Sim S₁.q F.q 3 (u.trans f) := by simpa using OG10.compose_sim hu hs
  let R := (u.trans f).symm.trans L
  have pr : PeriodCompatible F S₂ R := by
    intro l c v
    let x := fun k => (u.trans f).symm (v k)
    have h : periodTest S₁ l c x ↔ periodTest F l c v := by
      have hh := (pu l c x).trans (pf l c (fun k => u (x k)))
      have e : (fun k => f (u (x k))) = v := funext fun k => (u.trans f).apply_symm_apply (v k)
      rwa [e] at hh
    exact h.symm.trans (period l c x)
  have endCycle := finish R (OG10.cancel_sim hc sim) pr
  have z := realized_trans (by decide) (by decide)
    (realized_trans (by decide) (by decide) (compare u hu pu) hz) endCycle
  have eq : (u.trans f).trans R = L := by
    ext x
    exact congrArg L ((u.trans f).symm_apply_apply x)
  rwa [eq] at z

end OG10Bridge
