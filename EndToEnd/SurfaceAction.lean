import SurfaceGysin

/-! Resolution reduces an arbitrary algebraic kernel between surfaces
to proper pushforward after pullback. -/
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

open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.ProjectivePairing.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleOrthogonality.CM.Abelian
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
open OAI.Analysis.HodgeTheory.Decomposition.Definitions
set_option maxRecDepth 6000
variable {n : ℕ}

variable {A F R : Variety}

theorem graphPair_projections (g : R.toOver ⟶ (pairV A F).toOver) :
    graphPair (R := R) (X := A) (F := F)
      (g ≫ leftV A F) (g ≫ rightV A F) = g := by
  apply BinaryFan.IsLimit.hom_ext (tensorProductIsBinaryProduct A.toOver F.toOver)
  · exact graphPair_left _ _
  · exact graphPair_right _ _

theorem irreducible_kernel_graph
    (Z : CycleClass.Geometric.DimensionCycles.DimensionCycleSupport (pairV A F) A.complexDimension) :
    ∃ (R : Variety) (j : R.toOver ⟶ A.toOver) (b : R.toOver ⟶ F.toOver)
      (hd : R.complexDimension = F.complexDimension),
      Z.geometricCycleClass = kernelClass A F (resolvedKernel j b hd) := by
  obtain ⟨R,g,hg,hres,hdeg⟩ := CycleResolution.CM.Abelian.cycleSupport_has_resolution
    Resolution.Blowups.Strong.Construction.resolution_of_singularities Z
  have hd : R.complexDimension = F.complexDimension := by rw [dim_pair] at hdeg; omega
  refine ⟨R, g ≫ leftV A F, g ≫ rightV A F, hd, ?_⟩
  have h := pushedCycle_class DimensionPreserving.Construction.cycleClass_proper_pushforward
    (graphPair (R := R) (X := A) (F := F) (g ≫ leftV A F) (g ≫ rightV A F)) A.complexDimension hdeg
  rw [graphPair_projections] at h
  unfold kernelClass resolvedKernel
  rw [graphPair_projections]
  exact (Resolution.Construction.cycleClass_of_resolution Z g hg hres hdeg).trans h.symm

theorem graph_preserves_period (hf : F.complexDimension = 2)
    (j : R.toOver ⟶ A.toOver) (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension)
    (c : Fin n → ℂ) (v : Fin n → Even A 1)
    (h : surfacePeriod A c v ∈ A.pureBettiSubspace 2 0) :
    surfacePeriod F c (fun i => actH2 A F (kernelClass A F (resolvedKernel j b hd)) (v i))
      ∈ F.pureBettiSubspace 2 0 := by
  simp only [resolvedKernel_action j b hd (by omega)]
  apply surfacePeriod_push_mem b (by omega) hf
  rw [surfacePeriod_pull]
  exact complexBettiPullback_mem_pureBettiSubspace j 2 0 h

theorem surfacePeriod_add (c : Fin n → ℂ) (v w : Fin n → Even F 1) :
    surfacePeriod F c (fun i => v i + w i) = surfacePeriod F c v + surfacePeriod F c w := by
  simp only [surfacePeriod, map_add, smul_add, Finset.sum_add_distrib]

theorem surfacePeriod_scale (c : Fin n → ℂ) (v : Fin n → Even F 1) (r : ℚ) :
    surfacePeriod F c (fun i => r • v i) = (algebraMap ℚ ℂ r) • surfacePeriod F c v := by
  unfold surfacePeriod
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (algebraMap ℚ ℂ r)]
  exact congrArg (fun z : F.complexCohomology 2 => c i • z)
    (map_smul (F.rationalCohomologyInclusion 2).hom r (v i))

theorem act_add (a b : KernelClass A F) (v : Even A 1) :
    actH2 A F (a+b) v = actH2 A F a v + actH2 A F b v := by
  unfold actH2 pushQ
  simp only [cupQ_even, map_add, LinearMap.add_apply]

theorem algebraic_kernel_preserves_period (hf : F.complexDimension = 2)
    (a : KernelClass A F) (ha : a ∈ (pairV A F).geometricAlgebraicClasses A.complexDimension)
    (c : Fin n → ℂ) (v : Fin n → Even A 1)
    (h : surfacePeriod A c v ∈ A.pureBettiSubspace 2 0) :
    surfacePeriod F c (fun i => actH2 A F a (v i)) ∈ F.pureBettiSubspace 2 0 := by
  rw [Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricAlgebraicClasses_eq_span] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨Z,rfl⟩ := ha
    obtain ⟨R,j,b,hd,hz⟩ := irreducible_kernel_graph (A := A) (F := F) Z
    dsimp only
    rw [hz]
    exact graph_preserves_period hf j b hd c v h
  | zero =>
    simp [surfacePeriod, actH2, pushQ, cupQ_even]
  | add a b _ _ h₁ h₂ =>
    simp only [act_add, surfacePeriod_add]
    exact (F.pureBettiSubspace 2 0).add_mem h₁ h₂
  | smul r a _ ih =>
    simp only [act_smul, surfacePeriod_scale]
    exact (F.pureBettiSubspace 2 0).smul_mem _ ih

end OG10Bridge
