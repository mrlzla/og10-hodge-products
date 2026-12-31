import OrbitMultiplier

/-! A birational comparison on the resolved fixed surface and the
restriction square of a transported class. -/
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

open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction

variable {R F : Variety}

/-- Exceptional classes of the map b are divisors. Only the degree-two
cohomological statement is needed, and is explicit. -/
def ExceptionalDivisors (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) : Prop :=
  ∀ x : Even R 1, pushQ b 1 1 (by rw [hd]) x = 0 → x ∈ R.geometricAlgebraicClasses 1

theorem resolve_pairing (b : R.toOver ⟶ F.toOver) (hr : R.complexDimension = 2)
    (hf : F.complexDimension = 2) (deg : DegreeOnUnit b (hr.trans hf.symm) 1)
    (exc : ExceptionalDivisors b (hr.trans hf.symm))
    (x y : Even R 1) (hy : KilledByCurves R y) :
    testQ F 2 1 (by omega) (pushQ b 1 1 (by omega) x) (pushQ b 1 1 (by omega) y) =
      testQ R 2 1 (by omega) x y := by
  let z := pushQ b 1 1 (by omega) x
  have he : pullQ b 1 z - x ∈ R.geometricAlgebraicClasses 1 := by
    apply exc
    have hu := trace_pull b (hr.trans hf.symm) (by omega) 1 deg z
    rw [one_smul] at hu
    unfold pushQ at hu ⊢
    rw [map_sub, hu]
    exact sub_self _
  have hz := hy 1 hr.symm _ he
  rw [pushQ_test]
  change testQ R 2 1 _ (pullQ b 1 z) y = _
  apply sub_eq_zero.mp
  unfold testQ pairing at hz ⊢
  rw [map_sub, LinearMap.sub_apply, map_sub] at hz
  exact hz

variable {T : Type} [AddCommGroup T] [Module ℚ T]

/-- Pull the proposed moduli kernel to the resolved fixed surface.
This precedes the blowdown and requires no chosen marking on X. -/
def restrictedClass (A : Marked T 2) (X R : Variety) (j : R.toOver ⟶ X.toOver)
    (a : KernelClass (space A) X) (x : T) : Even R 1 :=
  pullQ j 1 (actH2 (space A) X a (A.vector x))

theorem restricted_transcendental (A : Marked T 2) (ha : CurveMark A)
    (X R : Variety) (j : R.toOver ⟶ X.toOver)
    (hx : 1 ≤ X.complexDimension) (hr : 1 ≤ R.complexDimension)
    (a : KernelClass (space A) X) (g : GeometricClass A X a) (x : T) :
    KilledByCurves R (restrictedClass A X R j a x) := by
  obtain ⟨z,rfl⟩ := geometricClass_cycle A X a g
  have h := kernel_preserves_curve_annihilator (A.dim.symm ▸ (by decide : 1 ≤ 2))
    (kernelClass (space A) X z) ⟨z,rfl⟩ (A.vector x) ((ha _).mpr ⟨x,rfl⟩)
  unfold restrictedClass
  rw [← transpose_graph_action j hr]
  exact kernel_preserves_curve_annihilator hx _ ⟨resolvedKernel j (𝟙 R.toOver) rfl,rfl⟩ _ h

/-- An abstract period-independent pairing on the invariant rational
space. Flatness is needed only for these pairing identities. The scalar c
is unknown, and the central and moving transcendental ranks may differ. -/
structure FlatRestriction (C : CentralThree) (A : Marked T 2)
    (X R : Variety) (j : R.toOver ⟶ X.toOver) (a : KernelClass (space A) X)
    (hr : R.complexDimension = 2) where
  W : Type
  [add : AddCommGroup W]
  [modQ : Module ℚ W]
  Q : LinearMap.BilinForm ℚ W
  B : LinearMap.BilinForm ℚ W
  c : ℚ
  proportional : ∀ x y, B x y = c * Q x y
  v : W
  seedQ : Q v v = squareTwo C.S C.hs C.x
  seedB : B v v = squareTwo C.F C.hf C.y
  place : T →ₗ[ℚ] W
  source : ∀ x y, Q (place x) (place y) = A.q x y
  restrict : ∀ x y, B (place x) (place y) =
    testQ R 2 1 (by rw [hr])
      (restrictedClass A X R j a x) (restrictedClass A X R j a y)

theorem flat_multiplier (C : CentralThree) (A : Marked T 2)
    (X R : Variety) (j : R.toOver ⟶ X.toOver) (a : KernelClass (space A) X)
    (hr : R.complexDimension = 2) (data : FlatRestriction C A X R j a hr) (x y : T) :
    testQ R 2 1 (by omega) (restrictedClass A X R j a x) (restrictedClass A X R j a y) =
      3 * A.q x y := by
  have hc : data.c = 3 := central_multiplier_three C data.c
    (data.seedB.symm.trans ((data.proportional _ _).trans (by rw [data.seedQ])))
  rw [← data.restrict, data.proportional, hc, data.source]

end OG10Bridge
