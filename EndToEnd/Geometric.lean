import KernelBetti
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Cup
import OAI.AlgebraicGeometry.Cycles.Functoriality.DimensionPreserving
import OAI.AlgebraicGeometry.Divisors.LineBundles.Graph.ChowNaturality
import OAI.AlgebraicGeometry.Divisors.LineBundles.Geometric.GraphPullback
import OAI.AlgebraicGeometry.CycleClass.Thom.Exterior

/-!
Rational cycle convolution. The two input lemmas below are adapted from
OpenAI, openai/math, CMReduction.Established and SurfaceConstructionQ
(see vendor/LICENSE and vendor/NOTICE). This avoids importing CM reduction.
-/
noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.Cycles.Functoriality

theorem geometricPullback : CycleOperations.CM.Construction.LineBundleCyclesInput := by
  intro X Y f p
  refine ⟨Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ X p, Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ Y p,
    Divisors.LineBundles.Graph.ChowPullback.BundleCycles.graphChowPullback f p, Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_isGeometric X p,
    Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_isGeometric Y p, Divisors.LineBundles.Geometric.GraphPullback.BundleCycles.graphChowPullback_isGeometric f p,
    ?_, Divisors.LineBundles.Graph.ChowNaturality.BundleCycles.graphChowPullback_cycleClass f p⟩
  intro clX clY pull hX hY hpull
  exact ⟨Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_eq_of_isGeometric X p clX hX,
    Divisors.LineBundles.Geometric.CycleClass.BundleCycles.geometricCycleClassQ_eq_of_isGeometric Y p clY hY,
    Divisors.LineBundles.Geometric.MapCharacterization.BundleCycles.isGeometricGraphPullback_unique f p pull (Divisors.LineBundles.Graph.ChowPullback.BundleCycles.graphChowPullback f p)
      hpull (Divisors.LineBundles.Geometric.GraphPullback.BundleCycles.graphChowPullback_isGeometric f p)⟩

variable {X Y Z D : Variety}

theorem pullQ_algebraic (f : X.toOver ⟶ Y.toOver) (p : ℕ) (a : Even Y p)
    (ha : a ∈ Y.geometricAlgebraicClasses p) :
    pullQ f p a ∈ X.geometricAlgebraicClasses p := by
  rw [← IntegralPresentation.CM.Construction.integral_presentation_geometricClasses] at ha ⊢
  exact CycleOperations.CM.Construction.rational_pullback_algebraic geometricPullback
    X.presentation Y.presentation f p a ha

theorem cupQ_algebraic (p q : ℕ) (a : Even X p) (b : Even X q)
    (ha : a ∈ X.geometricAlgebraicClasses p) (hb : b ∈ X.geometricAlgebraicClasses q) :
    cupQ X p q a b ∈ X.geometricAlgebraicClasses (p+q) :=
  Cup.CM.Construction.rational_cup_algebraic geometricPullback
    CycleClass.Thom.Exterior.cycle_class_exterior X p q a b ha hb

/-- The output is the proper cycle pushforward of a finite rational
representative of the intersection on D. No composition axiom. -/
theorem convolution_cycle (f : D.toOver ⟶ X.toOver) (g : D.toOver ⟶ Y.toOver)
    (h : D.toOver ⟶ Z.toOver) (p q r : ℕ)
    (hd : q + p + Z.complexDimension = r + D.complexDimension)
    (a : Even X p) (b : Even Y q)
    (ha : a ∈ X.geometricAlgebraicClasses p) (hb : b ∈ Y.geometricAlgebraicClasses q) :
    ∃ z : RatCycle Z r, Z.geometricCycleClassMap r z = convolution f g h p q r hd a b := by
  obtain ⟨w, hw⟩ := cupQ_algebraic q p _ _ (pullQ_algebraic g q b hb) (pullQ_algebraic f p a ha)
  refine ⟨UnitCap.cyclePushforward h (HodgeConjecture.SurfaceConstructionQ.CM.map_isProper h) (q+p) r hd w, ?_⟩
  rw [DimensionPreserving.Construction.cycleClass_proper_pushforward, hw]
  rfl


variable (A B C : Variety)

/-- Geometric composition on actual products, with no assumption about
operators or K3 geometry. Equality is on cycle classes, not in Chow. -/
theorem geometric_composition (z : KernelCycle A B) (w : KernelCycle B C) :
    ∃ v : KernelCycle A C, kernelClass A C v =
      compositeClass A B C (kernelClass A B z) (kernelClass B C w) :=
  convolution_cycle (firstTwo A B C) (rightV A (pairV B C)) (outerTwo A B C)
    _ _ _ (conv_degree A B C) _ _ ⟨z, rfl⟩ ⟨w, rfl⟩

end OG10Bridge
