import Composition

/-! A surface resolving a rational map from F to X gives a concrete
kernel on X × F. All formulas are for ordinary Betti cohomology. -/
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

variable {X F R : Variety}

def graphPair (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ F.toOver) :
    R.toOver ⟶ (pairV X F).toOver :=
  BinaryFan.IsLimit.lift (tensorProductIsBinaryProduct X.toOver F.toOver) j b

theorem graphPair_left (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ F.toOver) :
    graphPair j b ≫ leftV X F = j :=
  BinaryFan.IsLimit.lift_fst (tensorProductIsBinaryProduct _ _) _ _

theorem graphPair_right (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ F.toOver) :
    graphPair j b ≫ rightV X F = b :=
  BinaryFan.IsLimit.lift_snd (tensorProductIsBinaryProduct _ _) _ _

def resolvedKernel (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) : KernelCycle X F :=
  pushedCycle (graphPair j b) X.complexDimension (by rw [dim_pair]; omega)

theorem cupQ_unit_one (v : Even R 1) :
    cupQ R 0 1 (UnitCap.cohomologyUnit R) v = v := by
  rw [cupQ_even]
  exact eq_of_heq (EvenAlgebra.CM.Construction.evenCup_one_left_heq (R := ℚ)
    (Betti.Scheme.schemePointSpace R.toOver) 1 v)

theorem resolvedKernel_action (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) (hf : 1 ≤ F.complexDimension)
    (u : Even X 1) :
    actH2 X F (kernelClass X F (resolvedKernel j b hd)) u =
      pushQ b 1 1 (by omega) (pullQ j 1 u) := by
  have he : kernelClass X F (resolvedKernel j b hd) =
      pushQ (graphPair j b) 0 X.complexDimension (by rw [dim_pair]; omega)
        (UnitCap.cohomologyUnit R) :=
    pushedCycle_class DimensionPreserving.Construction.cycleClass_proper_pushforward _ _ _
  rw [he]
  unfold actH2
  rw [← pushQ_right _ _ _ _ _ (by rw [dim_pair]; omega),
    cupQ_unit_one, pullQ_comp, graphPair_left, pushQ_comp _ _ _ _ _ _ _ hf, graphPair_right]

theorem pushQ_identity (u : Even X 1) (hx : 1 ≤ X.complexDimension) :
    pushQ (X := X) (Y := X) (𝟙 X.toOver) 1 1 rfl u = u := by
  let n := 2*(X.complexDimension-1)
  have hn : n+(1+1) = 2*X.complexDimension := by unfold n; omega
  apply IntersectionTheory.ProjectionFormula.Cohomology.Construction.pairing_ext_right
    (Poincare.CM.Construction.nativePoincareData X) hn
  intro c
  change testQ X n 1 hn c _ = testQ X n 1 hn c _
  rw [pushQ_test, CupPullback.CM.Construction.scheme_pullback_id]

theorem transpose_graph_action (j : F.toOver ⟶ X.toOver)
    (hf : 1 ≤ F.complexDimension) (u : Even X 1) :
    actH2 X F (kernelClass X F (resolvedKernel j (𝟙 F.toOver) rfl)) u = pullQ j 1 u := by
  rw [resolvedKernel_action _ _ _ hf, pushQ_identity _ hf]

end OG10Bridge
