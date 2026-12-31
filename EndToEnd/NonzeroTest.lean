import OrbitScaling
import SurfaceAction

/-! On a surface period outside the rational nonscalar eigenloci one
can replace the prescribed period equation by nonvanishing. -/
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

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n p : ℕ}
variable {K3 : Marked T 2 → Prop} {S : Marked T 2}

/-- Genericity of the period line. This excludes every nonscalar rational
operator preserving the line, without assuming that it is algebraic. -/
def ScalarLine (P : PeriodFrame T n) (F : Marked T 2) : Prop :=
  ∀ f : Module.End ℚ T, periodValue P (space F) (F.vector.comp f) ∈
    (space F).pureBettiSubspace 2 0 → ∃ r : ℚ, f = r • LinearMap.id

theorem scalar_action (P : PeriodFrame T n) (A F : Marked T 2)
    (pa : HasPeriod P A) (ha : CurveMark A) (hf : CurveMark F)
    (generic : ScalarLine P F) (z : KernelCycle (space A) (space F)) :
    ∃ r : ℚ, kernelOn A F (kernelClass _ _ z) = r • F.vector := by
  let k := kernelOn A F (kernelClass _ _ z)
  have he (x : T) : k x ∈ LinearMap.range F.vector := by
    apply (hf _).mp
    exact kernel_preserves_curve_annihilator (A.dim.symm ▸ (by decide : 1 ≤ 2))
      (kernelClass (space A) (space F) z) ⟨z,rfl⟩ _ ((ha _).mpr ⟨x,rfl⟩)
  obtain ⟨g, hg⟩ := F.vector.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (marking_injective F))
  have hk : F.vector.comp (g.comp k) = k := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := he x
    change F.vector (g (k x)) = k x
    rw [← hy]
    exact congrArg F.vector (LinearMap.congr_fun hg y)
  have hper : periodValue P (space A) A.vector ∈ (space A).pureBettiSubspace 2 0 := by
    rw [pa]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hmem : periodValue P (space F) (F.vector.comp (g.comp k)) ∈
      (space F).pureBettiSubspace 2 0 := by
    rw [hk]
    exact algebraic_kernel_preserves_period (A := space A) F.dim
      (kernelClass _ _ z) ⟨z,rfl⟩ P.coeff (fun i => A.vector (P.basis i)) hper
  obtain ⟨r, hr⟩ := generic (g.comp k) hmem
  refine ⟨r, ?_⟩
  rw [hr] at hk
  exact hk.symm.trans (by ext x; simp)

def NonzeroTest (D : SurfacePlacement K3 S p n) : Prop :=
  ∃ (X : Variety) (_ : NativeConnected X) (_ : X.complexDimension = 10)
    (R : Variety) (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space D.F).toOver)
    (hd : R.complexDimension = (space D.F).complexDimension)
    (a : KernelClass (space D.A) X),
    GeometricClass D.A X a ∧ ∃ x : T, throughOn D.A X D.F R j b hd a x ≠ 0

theorem composite_of_nonzero (D : SurfacePlacement K3 S p n)
    (generic : ScalarLine D.frame D.F) (nz : NonzeroTest D) : CompositeTest D := by
  obtain ⟨X,hc,hx,R,j,b,hd,a,g,x,nx⟩ := nz
  obtain ⟨z, rfl⟩ := geometricClass_cycle D.A X a g
  have hf : 1 ≤ (space D.F).complexDimension := D.F.dim.symm ▸ (by decide : 1 ≤ 2)
  obtain ⟨w, hw⟩ := @compose_H2_cycles (space D.A) X (space D.F)
    D.A.connected hc D.F.connected (by omega) hf z (resolvedKernel j b hd)
  have eq : kernelOn D.A D.F (kernelClass _ _ w) =
      throughOn D.A X D.F R j b hd (kernelClass _ _ z) := by
    apply LinearMap.ext
    intro y
    exact (hw (D.A.vector y)).trans (resolvedKernel_action j b hd hf _)
  obtain ⟨r,hr⟩ := scalar_action D.frame D.A D.F D.modLine
    D.modCurves D.fixedCurves generic w
  rw [eq] at hr
  have nr : r ≠ 0 := by
    intro er
    apply nx
    rw [hr, er, zero_smul, LinearMap.zero_apply]
  exact composite_of_multiple D X hc hx R j b hd _ g r nr hr

theorem theorem_one_nonzero (D : SurfacePlacement K3 S 3 n)
    (generic : ScalarLine D.frame D.F) (nz : NonzeroTest D)
    (compare : IsometryInput S D.A) (S₂ : Marked T 2) (finish : IsometryInput D.F S₂)
    (L : OG10.Operator T) (sim : OG10.Sim S.q S₂.q 3 L) (period : PeriodCompatible S S₂ L) :
    Realized S S₂ L :=
  theorem_one_composite D (composite_of_nonzero D generic nz) compare S₂ finish L sim period

end OG10Bridge
