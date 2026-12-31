import CycleOrthogonality
import ResolvedGraph

/-! The contribution of a divisor external from the two factors to the
normalized degree-four Mukai kernel. All classes here are native Betti classes. -/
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

open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Poincare.CM.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction

variable (S : Variety)

def actionFour (hs : S.complexDimension = 2) (u : Even S 1) :
    Even (pairV S S) 2 →ₗ[ℚ] Even S 1 where
  toFun a := pushQ (rightV S S) 3 1 (by rw [dim_pair]; omega)
    (cupQ _ 2 1 a (pullQ (leftV S S) 1 u))
  map_add' a b := by
    unfold pushQ
    simp only [cupQ_even, map_add, LinearMap.add_apply]
  map_smul' r a := by
    unfold pushQ
    simp only [cupQ_even, map_smul, LinearMap.smul_apply, RingHom.id_apply]

def degreeFour (hs : S.complexDimension = 2) (a : KernelClass S S) : Even (pairV S S) 2 :=
  cast (congrArg (fun k => Even (pairV S S) k) hs) a

variable (hs : S.complexDimension = 2)
include hs
theorem actionFour_agrees (a : KernelClass S S) (u : Even S 1) :
    actionFour S hs u (degreeFour S hs a) = actH2 S S a u := by
  have aux : ∀ (k : ℕ) (e : k = 2) (x : Even (pairV S S) k),
      actionFour S hs u (cast (congrArg (fun t => Even (pairV S S) t) e) x) =
        pushQ (rightV S S) (k+1) 1 (by rw [dim_pair]; omega)
          (cupQ _ k 1 x (pullQ (leftV S S) 1 u)) := by
    intro k e x
    subst k
    rfl
  exact aux _ hs a

theorem divisor_cup_zero [PathConnectedSpace S.analyticSpace]
    (D u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1) (hu : KilledByCurves S u) :
    cupQ S 1 1 D u = 0 := by
  have h := hu 1 hs.symm D hd
  apply TopTrace.CM.Construction.rationalTopIntegral_injective S 4 (by omega)
  rw [map_zero]
  have eq : cupQ S 1 1 D u = cup (Betti.Scheme.schemePointSpace S.toOver) 2 2 D u := rfl
  rw [eq]
  exact h

theorem pure_left_zero (a : Even S 2) (u : Even S 1) :
    actionFour S hs u (pullQ (leftV S S) 2 a) = 0 := by
  have h := S.rationalCohomology_eq_zero_of_dimension_lt 6 (by omega) (cupQ S 2 1 a u)
  change pushQ _ _ _ _ (cupQ _ 2 1 _ _) = 0
  rw [← pullQ_cup, h]
  unfold pushQ pullQ
  rw [map_zero, map_zero]

theorem pure_right_zero (a : Even S 2) (u : Even S 1) :
    actionFour S hs u (pullQ (rightV S S) 2 a) = 0 := by
  have hd : 2+2 = 2*S.complexDimension := by omega
  apply pairing_ext_right (nativePoincareData S) hd
  intro b
  change testQ S 2 1 hd b (pushQ (rightV S S) 3 1 (by rw [dim_pair]; omega)
    (cupQ _ 2 1 (pullQ (rightV S S) 2 a) (pullQ (leftV S S) 1 u))) =
    testQ S 2 1 hd b 0
  rw [pushQ_test]
  have hz := S.rationalCohomology_eq_zero_of_dimension_lt 6 (by omega) (cupQ S 1 2 b a)
  have he := testQ_cup (pairV S S) 1 2 1 (by rw [dim_pair]; omega)
    (pullQ (rightV S S) 1 b) (pullQ (rightV S S) 2 a) (pullQ (leftV S S) 1 u)
  refine he.trans ?_
  rw [← pullQ_cup, hz]
  simp [pullQ, testQ, pairing]

theorem mixed_zero [PathConnectedSpace S.analyticSpace]
    (D E u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1) (hu : KilledByCurves S u) :
    actionFour S hs u (cupQ _ 1 1 (pullQ (rightV S S) 1 E) (pullQ (leftV S S) 1 D)) = 0 := by
  change pushQ (rightV S S) 3 1 (by rw [dim_pair]; omega)
    (cupQ _ (1+1) 1 (cupQ _ 1 1 _ _) (pullQ (leftV S S) 1 u)) = 0
  rw [cupQ_assoc_one, ← pullQ_cup, divisor_cup_zero S hs D u hd hu]
  simp only [pullQ, pushQ, cupQ_even, map_zero]

omit hs in
def externalSquare (D E : Even S 1) : Even (pairV S S) 2 :=
  let v := pullQ (leftV S S) 1 D + pullQ (rightV S S) 1 E
  cupQ _ 1 1 v v

theorem support_correction_zero [PathConnectedSpace S.analyticSpace]
    (D E u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1) (hu : KilledByCurves S u) :
    actionFour S hs u ((-1/2 : ℚ) • externalSquare S D E) = 0 := by
  let d := pullQ (leftV S S) 1 D
  let e := pullQ (rightV S S) 1 E
  have add : externalSquare S D E = cupQ _ 1 1 d d + cupQ _ 1 1 d e +
      (cupQ _ 1 1 e d + cupQ _ 1 1 e e) := by
    simp only [externalSquare, d, e, cupQ_even, map_add, LinearMap.add_apply]
    ac_rfl
  have comm : cupQ _ 1 1 d e = cupQ _ 1 1 e d := eq_of_heq (cupQ_swap _ 1 1 d e)
  rw [map_smul, add, comm]
  unfold d e
  rw [← pullQ_cup, ← pullQ_cup]
  simp only [map_add, pure_left_zero S hs, pure_right_zero S hs, mixed_zero S hs D E u hd hu,
    add_zero, smul_zero]

end OG10Bridge
