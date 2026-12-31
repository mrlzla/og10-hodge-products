import Geometric
import TraceChange

/-! Composition on H² with honest rational cycle witnesses. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Poincare.CM.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.CupPullback.CM.Construction

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Variety}

variable (A B C : Variety)

theorem act_smul (r : ℚ) (a : KernelClass A B) (u : Even A 1) :
    actH2 A B (r • a) u = r • actH2 A B a u := by
  unfold actH2 pushQ
  rw [cupQ_even, cupQ_even, map_smul, LinearMap.smul_apply, map_smul]

theorem act_composite [PathConnectedSpace A.analyticSpace] [PathConnectedSpace B.analyticSpace]
    [PathConnectedSpace C.analyticSpace]
    (hb : 1 ≤ B.complexDimension) (hc : 1 ≤ C.complexDimension) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ (a : KernelClass A B) (b : KernelClass B C) (u : Even A 1),
      actH2 A C (compositeClass A B C a b) u =
        k • actH2 B C b (actH2 A B a u) := by
  let : PathConnectedSpace (pairV B C).analyticSpace :=
    Projection.CM.Construction.projectiveProduct_pathConnected B C
  have hd : 1 ≤ (pairV B C).complexDimension := by rw [dim_pair]; omega
  obtain ⟨k, nk, hk⟩ := integration_change A B (pairV B C) hb hd (leftV B C)
    (firstTwo A B C) (firstTwo_left A B C) (firstTwo_right A B C)
  refine ⟨k, nk, ?_⟩
  intro a b u
  let x := cupQ (pairV A B) A.complexDimension 1 a (pullQ (leftV A B) 1 u)
  have he := hk x
  change pushQ (rightV A (pairV B C)) (A.complexDimension+1) 1
      (by rw [dim_pair A]; omega) (pullQ (firstTwo A B C) (A.complexDimension+1) x) =
    k • pullQ (leftV B C) 1 (actH2 A B a u) at he
  let w := cupQ (tripleV A B C) B.complexDimension (A.complexDimension+1)
    (pullQ (rightV A (pairV B C)) _ b) (pullQ (firstTwo A B C) _ x)
  have hleft : actH2 A C (compositeClass A B C a b) u =
      pushQ (rightV A C) (A.complexDimension+1) 1 (by rw [dim_pair]; omega)
        (pushQ (outerTwo A B C) ((B.complexDimension+A.complexDimension)+1)
          (A.complexDimension+1) (by have := conv_degree A B C; omega) w) := by
    unfold actH2 compositeClass convolution
    rw [← pushQ_right _ _ _ _ _ (by rw [dim_pair]; omega), cupQ_assoc_one]
    unfold w x
    rw [pullQ_cup, pullQ_comp, pullQ_comp, firstTwo_left, outerTwo_left]
  have hright :
      pushQ (rightV B C) (B.complexDimension+1) 1 (by rw [dim_pair]; omega)
        (pushQ (rightV A (pairV B C)) (B.complexDimension+(A.complexDimension+1))
          (B.complexDimension+1) (by rw [dim_pair A]; omega) w) =
        k • actH2 B C b (actH2 A B a u) := by
    unfold w
    rw [pushQ_projection _ _ _ 1 (by rw [dim_pair A]; omega) (by rw [dim_pair]; omega), he]
    change pushQ _ _ _ _ (cupQ _ _ _ b (k • _)) = k • pushQ _ _ _ _ (cupQ _ _ _ b _)
    unfold pushQ
    rw [cupQ_even, cupQ_even, map_smul, map_smul]
  rw [hleft, ← hright, pushQ_comp _ _ _ _ _ _ _ hc, pushQ_comp _ _ _ _ _ _ _ hc, outerTwo_right]
  rfl

/-- The factor from comparing product traces is absorbed in the finite
rational output cycle. There is no action or cycle existence premise. -/
theorem compose_H2_cycles [PathConnectedSpace A.analyticSpace] [PathConnectedSpace B.analyticSpace]
    [PathConnectedSpace C.analyticSpace]
    (hb : 1 ≤ B.complexDimension) (hc : 1 ≤ C.complexDimension)
    (z : KernelCycle A B) (w : KernelCycle B C) :
    ∃ v : KernelCycle A C, ∀ u : Even A 1, actH2 A C (kernelClass A C v) u =
      actH2 B C (kernelClass B C w) (actH2 A B (kernelClass A B z) u) := by
  obtain ⟨v, hv⟩ := geometric_composition A B C z w
  obtain ⟨k, nk, hk⟩ := act_composite A B C hb hc
  refine ⟨k⁻¹ • v, ?_⟩
  intro u
  have hv' : kernelClass A C (k⁻¹ • v) = k⁻¹ • kernelClass A C v := map_smul _ _ _
  rw [hv', act_smul, hv, hk, inv_smul_smul₀ nk]

end OG10Bridge
