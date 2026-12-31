import PicardComparison
import QuasiUniversal

/-! The graphs in the K₀ calculation are prime closed supports with
coefficient one in the original geometric cycle model. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.HodgeConjecture.SurfaceConstructionQ.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Foundations.Scheme.SupportDimension
open TopologicalSpace
set_option backward.isDefEq.respectTransparency false

variable (S : Variety)

def graphMap (f : S.toOver ⟶ S.toOver) : S.toOver ⟶ (pairV S S).toOver :=
  graphPair f (𝟙 S.toOver)

theorem graph_ret (f : S.toOver ⟶ S.toOver) :
    graphMap S f ≫ rightV S S = 𝟙 _ := graphPair_right _ _

theorem graph_closed (f : S.toOver ⟶ S.toOver) : IsClosedImmersion (graphMap S f).left := by
  let : IsProper (rightV S S).left := map_isProper _
  have he : (graphMap S f).left ≫ (rightV S S).left = 𝟙 S.carrier :=
    congrArg (fun g : S.toOver ⟶ S.toOver => g.left) (graph_ret S f)
  let : IsClosedImmersion ((graphMap S f).left ≫ (rightV S S).left) := by
    have hi (V : Scheme.{0}) : IsClosedImmersion (𝟙 V) := by infer_instance
    rw [he]
    exact hi S.carrier
  exact IsClosedImmersion.of_comp _ (rightV S S).left

theorem unit_push_id (x : Even S 0) :
    pushQ (X := S) (Y := S) (𝟙 S.toOver) 0 0 rfl x = x := by
  have hn : 2*S.complexDimension+(0+0) = 2*S.complexDimension := by omega
  apply pairing_ext_right (Poincare.CM.Construction.nativePoincareData S) hn
  intro c
  change testQ S _ 0 hn c _ = testQ S _ 0 hn c _
  rw [pushQ_test, CupPullback.CM.Construction.scheme_pullback_id]

theorem graph_push_unit (f : S.toOver ⟶ S.toOver) (hs : S.complexDimension = 2) :
    pushQ (rightV S S) 2 0 (by rw [dim_pair];omega)
      (pushQ (graphMap S f) 0 2 (by rw [dim_pair];omega) (UnitCap.cohomologyUnit S)) =
        UnitCap.cohomologyUnit S := by
  rw [pushQ_comp _ _ _ _ _ _ _ (by omega), graph_ret, unit_push_id]

abbrev fullSupport (S : Variety) := Support.Construction.fullCycleSupport S

theorem graph_dimension (f : S.toOver ⟶ S.toOver) (hs : S.complexDimension = 2)
    [PathConnectedSpace S.analyticSpace] :
    supportTranscendenceDimension (UnitCap.imageSupport (graphMap S f) (fullSupport S))
      (pairV S S).structureMap =
      supportTranscendenceDimension (fullSupport S).val S.structureMap := by
  by_contra hn
  have hd : 0+(pairV S S).complexDimension = 2+S.complexDimension := by rw [dim_pair]; omega
  have he := pushedCycle_class DimensionPreserving.Construction.cycleClass_proper_pushforward
    (graphMap S f) 2 hd
  rw [pushedCycle, fullCycle, UnitCap.cyclePushforward_single,
    UnitCap.cyclePushforwardGenerator_of_dimension_ne (graphMap S f) 0 2 hd (fullSupport S) hn,
    smul_zero, map_zero] at he
  have e := graph_push_unit S f hs
  unfold pushQ at e
  rw [← he, map_zero] at e
  exact TopTrace.CM.Construction.rationalUnit_ne_zero S e.symm

def graphPoint (f : S.toOver ⟶ S.toOver) : (pairV S S).carrier :=
  (graphMap S f).left (fullSupport S).genericPoint

theorem graph_coheight (f : S.toOver ⟶ S.toOver) (hs : S.complexDimension = 2)
    [PathConnectedSpace S.analyticSpace] : Order.coheight (graphPoint S f) = 2 := by
  have he := UnitCap.imageCodimension_eq (graphMap S f) 0 2
    (by rw [dim_pair]; omega) (fullSupport S) (graph_dimension S f hs)
  let y := finiteModel (pairV S S)
  have hc := coheight_eq y (graphPoint S f)
  have hd := Reference.CycleCodimension.originalPoint_dimensionCodimension
    (pairV S S) (graphPoint S f) _ hc
  have eq : cod y (graphPoint S f) = 2 := hd.symm.trans he
  rw [eq] at hc
  exact hc

def nativePrime (V : Variety) (x : V.carrier) (hx : Order.coheight x = 2) : Even V 2 :=
  DimensionCycleSupport.geometricCycleClass (V := V) (p := 2)
    ⟨irreducibleSetEquivPoints.symm x, Reference.CycleCodimension.originalPoint_dimensionCodimension V x 2 hx⟩

theorem graph_prime_eq (f : S.toOver ⟶ S.toOver) (hs : S.complexDimension = 2)
    [PathConnectedSpace S.analyticSpace] :
    nativePrime (pairV S S) (graphPoint S f) (graph_coheight S f hs) = graphFour S hs f := by
  let : IsClosedImmersion (graphMap S f).left := graph_closed S f
  have hd : 0+(pairV S S).complexDimension = 2+S.complexDimension := by rw [dim_pair]; omega
  have aux : ∀ (k : ℕ) (e : k = 2) (h : 0+(pairV S S).complexDimension = k+S.complexDimension),
      cast (congrArg (fun i => Even (pairV S S) i) e)
        ((pairV S S).geometricCycleClassMap k (pushedCycle (graphMap S f) k h)) =
        (pairV S S).geometricCycleClassMap 2 (pushedCycle (graphMap S f) 2 hd) := by
    intro k e h
    subst k
    rfl
  refine Eq.trans ?_ (aux S.complexDimension hs (by omega)).symm
  rw [pushedCycle, fullCycle, UnitCap.cyclePushforward_single,
    UnitCap.cyclePushforwardGenerator_of_dimension_eq _ _ _ _ _ (graph_dimension S f hs),
    BirationalDegree.Construction.residueDegree_eq_one_of_immersion, Nat.cast_one, one_smul,
    OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_single, one_smul]
  rfl

end OG10Bridge
