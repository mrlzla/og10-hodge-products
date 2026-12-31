import CycleOrthogonality
import PeriodDetection
import ResolvedGraph

/-! A projected (2,0) calculation suffices when the marked subspaces
are the annihilators of curve classes. -/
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

attribute [-instance] OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.instTopologicalSpace

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n i j : ℕ}

def CurveMark (M : Marked T i) : Prop :=
  ∀ x : Even (space M) 1, KilledByCurves (space M) x ↔ x ∈ LinearMap.range M.vector

theorem marked_divisor_zero (M : Marked T i) (x : T)
    (h : M.vector x ∈ (space M).geometricAlgebraicClasses 1) : x = 0 := by
  obtain ⟨B, e, hp, hv⟩ := M.marking
  have hd : (e x).val ∈ NS M.S := by
    apply (mem_algebraic_iff_native M.S 1 _).mpr
    rw [← hv, LinearEquiv.symm_apply_apply]
    exact h
  apply M.nd.1
  intro y
  rw [← hp]
  exact (e y).property _ hd

theorem curveMark_separates {M : Marked T i} (hm : CurveMark M) :
    SeparatesDivisors (space M) := by
  intro x hx ht
  obtain ⟨v, rfl⟩ := (hm x).mp ht
  rw [marked_divisor_zero M v hx, map_zero]

def kernelOn (M : Marked T i) (N : Marked T j)
    (a : KernelClass (space M) (space N)) : T →ₗ[ℚ] Even (space N) 1 where
  toFun x := actH2 _ _ a (M.vector x)
  map_add' x y := by
    unfold actH2 pushQ pullQ
    simp only [cupQ_even, map_add]
  map_smul' r x := by
    unfold actH2 pushQ pullQ
    simp only [cupQ_even, map_smul, RingHom.id_apply]

/-- Equality in degree two after projecting away at most divisor classes.
Taking the identity also allows an exact period computation. -/
def MatchModuloDivisors (P : PeriodFrame T n) (Y : Variety)
    (f g : T →ₗ[ℚ] Even Y 1) : Prop :=
  ∃ π : Module.End ℚ (Even Y 1), LinearMap.ker π ≤ Y.geometricAlgebraicClasses 1 ∧
    periodValue P Y (π.comp f) = periodValue P Y (π.comp g)

theorem exact_period_match (P : PeriodFrame T n) (Y : Variety)
    (f g : T →ₗ[ℚ] Even Y 1) (h : periodValue P Y f = periodValue P Y g) :
    MatchModuloDivisors P Y f g := by
  refine ⟨LinearMap.id, ?_, h⟩
  simp

/-- Proves equality of rational actions including all boundary terms. -/
theorem lift_projected_period (P : PeriodFrame T n) {M : Marked T i} {N : Marked T j}
    (hi : 1 ≤ i) (hm : CurveMark M) (hn : CurveMark N)
    (a : KernelClass (space M) (space N))
    (ha : a ∈ (pairV (space M) (space N)).geometricAlgebraicClasses (space M).complexDimension)
    (h : MatchModuloDivisors P (space N) (kernelOn M N a) N.vector) :
    kernelOn M N a = N.vector := by
  obtain ⟨π, hker, he⟩ := h
  have hh := period_detects P (space N) _ _ he
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply curveMark_separates hn
  · apply hker
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hh x
  · exact curve_annihilator_sub
      (kernel_preserves_curve_annihilator (M.dim.symm ▸ hi) a ha _
        ((hm _).mpr ⟨x, rfl⟩)) ((hn _).mpr ⟨x, rfl⟩)

theorem realized_projected (P : PeriodFrame T n) {M : Marked T i} {N : Marked T j}
    (hi : 1 ≤ i) (hm : CurveMark M) (hn : CurveMark N)
    (z : KernelCycle (space M) (space N))
    (h : MatchModuloDivisors P (space N)
      (kernelOn M N (kernelClass (space M) (space N) z)) N.vector) :
    Realized M N (LinearEquiv.refl ℚ T) := by
  have he := lift_projected_period P hi hm hn _ ⟨z, rfl⟩ h
  exact ⟨z, fun x => LinearMap.congr_fun he x⟩

/-- Actual cohomological restriction through a resolution of the graph. -/
def resolvedOn (M : Marked T i) (N : Marked T j) (R : Variety)
    (a : R.toOver ⟶ (space M).toOver) (b : R.toOver ⟶ (space N).toOver)
    (hd : R.complexDimension = (space N).complexDimension) : T →ₗ[ℚ] Even (space N) 1 :=
  (UnitCap.cohomologyPushforward b (map_isProper b) 1 1 (by rw [hd])).comp
    ((Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 2 a).hom.comp M.vector)

theorem realized_resolved (P : PeriodFrame T n) {M : Marked T i} {N : Marked T j}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hm : CurveMark M) (hn : CurveMark N)
    (R : Variety) (a : R.toOver ⟶ (space M).toOver) (b : R.toOver ⟶ (space N).toOver)
    (hd : R.complexDimension = (space N).complexDimension)
    (h : MatchModuloDivisors P (space N) (resolvedOn M N R a b hd) N.vector) :
    Realized M N (LinearEquiv.refl ℚ T) := by
  apply realized_projected P hi hm hn (resolvedKernel a b hd)
  have he : kernelOn M N (kernelClass _ _ (resolvedKernel a b hd)) = resolvedOn M N R a b hd := by
    apply LinearMap.ext
    intro x
    exact resolvedKernel_action a b hd (N.dim.symm ▸ hj) _
  rwa [he]

end OG10Bridge
