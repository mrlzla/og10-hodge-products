import CompositePeriod

/-! A surface-only test with arbitrary target operator. This criterion does
not need an isometry theorem, K3 predicate or marking on the ambient variety. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.Cycles.Functoriality
open CategoryTheory.Limits CartesianMonoidalCategory
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
attribute [-instance] OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.instTopologicalSpace

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

/-- The original Marked type allows an arbitrary ambient form. For
surfaces require the marking to be for the usual cup-product pairing. -/
def IntersectionMarked (M : Marked T 2) : Prop :=
  ∃ (B : LinearMap.BilinForm ℚ (H^(2*1)(M.S; ℚ)))
    (e : T ≃ₗ[ℚ] Transcendental M.S B),
    (∀ x, betti M.S 1 (M.vector x) = e x) ∧
    ∀ x y : Even (space M) 1, B (betti M.S 1 x) (betti M.S 1 y) =
      testQ (space M) 2 1 (by have h : (space M).complexDimension = 2 := M.dim; omega) x y

theorem curveMark_surface {M : Marked T 2} (hm : IntersectionMarked M) : CurveMark M := by
  obtain ⟨B, e, hv, pair⟩ := hm
  intro u
  constructor
  · intro hu
    have hu' : betti M.S 1 u ∈ Transcendental M.S B := by
      intro a ha
      have hh := hu 1 M.dim.symm ((betti M.S 1).symm a)
        ((mem_algebraic_iff_native M.S 1 a).mp ha)
      exact (congrArg (fun z => B z (betti M.S 1 u))
        ((betti M.S 1).apply_symm_apply a).symm).trans
          ((pair ((betti M.S 1).symm a) u).trans hh)
    obtain ⟨v, he⟩ := e.surjective ⟨_, hu'⟩
    exact ⟨v, (betti M.S 1).injective ((hv v).trans (congrArg Subtype.val he))⟩
  · rintro ⟨x, rfl⟩ m hd a ha
    have dim : (space M).complexDimension = 2 := M.dim
    have eq : m = 1 := by omega
    subst m
    have hh : betti M.S 1 a ∈ NS M.S := by
      apply (mem_algebraic_iff_native M.S 1 _).mpr
      rwa [LinearEquiv.symm_apply_apply]
    rw [← pair, hv]
    exact (e x).property _ hh

/-- For *any* candidate cycle this period test is necessary and sufficient
for its full rational action on T. No condition on the action outside T. -/
theorem period_criterion (P : PeriodFrame T n) (A F : Marked T 2)
    (ha : CurveMark A) (hf : CurveMark F) (L : T →ₗ[ℚ] T)
    (z : KernelCycle (space A) (space F)) :
    kernelOn A F (kernelClass _ _ z) = F.vector.comp L ↔
      MatchModuloDivisors P (space F) (kernelOn A F (kernelClass _ _ z)) (F.vector.comp L) := by
  constructor
  · intro he
    rw [he]
    exact exact_period_match _ _ _ _ rfl
  · rintro ⟨π, hker, he⟩
    have hh := period_detects P (space F) _ _ he
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    apply curveMark_separates hf
    · apply hker
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hh x
    · exact curve_annihilator_sub
        (kernel_preserves_curve_annihilator (A.dim.symm ▸ (by decide : 1 ≤ 2))
          (kernelClass (space A) (space F) z) ⟨z, rfl⟩ _
          ((ha _).mpr ⟨x, rfl⟩)) ((hf _).mpr ⟨L x, rfl⟩)

/-- Compare directly with L on the target surface. The coefficient
independence used in this argument is a theorem, not an input. -/
theorem direct_surface_test (A F : Marked T 2)
    (ha : IntersectionMarked A) (hf : IntersectionMarked F)
    (basis : Module.Basis (Fin n) ℚ T) (c : Fin n → ℂ)
    (line : (space A).pureBettiSubspace 2 0 =
      Submodule.span ℂ {surfacePeriod (space A) c (fun k => A.vector (basis k))})
    (L : OG10.Operator T) (X : Variety) (hc : NativeConnected X) (hx : 1 ≤ X.complexDimension)
    (R : Variety) (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space F).toOver)
    (hd : R.complexDimension = (space F).complexDimension)
    (a : KernelClass (space A) X) (g : GeometricClass A X a)
    (check : MatchModuloDivisors (frameOfSurface A (curveMark_surface ha) basis c line)
      (space F) (throughOn A X F R j b hd a) (F.vector.comp L.toLinearMap)) :
    Realized A F L := by
  obtain ⟨z, rfl⟩ := geometricClass_cycle A X a g
  have hF : 1 ≤ (space F).complexDimension := F.dim.symm ▸ (by decide : 1 ≤ 2)
  obtain ⟨w, hw⟩ := @compose_H2_cycles (space A) X (space F)
    A.connected hc F.connected hx hF z (resolvedKernel j b hd)
  have eq : kernelOn A F (kernelClass _ _ w) =
      throughOn A X F R j b hd (kernelClass _ _ z) := by
    apply LinearMap.ext
    intro x
    exact (hw (A.vector x)).trans (resolvedKernel_action j b hd hF _)
  rw [← eq] at check
  have he := (period_criterion _ A F (curveMark_surface ha) (curveMark_surface hf)
    L.toLinearMap w).mpr check
  exact ⟨w, fun x => LinearMap.congr_fun he x⟩

end OG10Bridge
