import SegreKernel
import ProjectedPeriod

/-! Degree-two power sums on a splitting space. This uses the native
Betti action and does not identify a K₀ in a different cohomology theory. -/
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


variable {Y : Variety}

/-- A certificate for a cohomology class. It includes a test class of
nonzero degree along the fibers and the splitting formula in cohomology.
No cycle of codimension two on the target is supplied. -/
structure RootSplitting (Y : Variety) (a : Even Y 2) where
  P : Variety
  π : P.toOver ⟶ Y.toOver
  k : ℕ
  dim : P.complexDimension = Y.complexDimension + k
  test : Even P k
  test_alg : test ∈ P.geometricAlgebraicClasses k
  degree : ℚ
  nonzero : degree ≠ 0
  trace_eq : pushQ π k 0 (by rw [dim]; omega) test = degree • UnitCap.cohomologyUnit Y
  count : ℕ
  roots : Fin count → Even P 1
  hodge : ∀ i, P.IsRationalHodgeClass 1 (roots i)
  weights : Fin count → ℚ
  split : pullQ π 2 a = ∑ i, weights i • cupQ P 1 1 (roots i) (roots i)

theorem root_splitting_algebraic {a : Even Y 2} (hy : 2 ≤ Y.complexDimension)
    (s : RootSplitting Y a) : a ∈ Y.geometricAlgebraicClasses 2 := by
  have hr (i : Fin s.count) : s.roots i ∈ s.P.geometricAlgebraicClasses 1 :=
    HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional
      s.P (s.roots i) (s.hodge i)
  have hp : pullQ s.π 2 a ∈ s.P.geometricAlgebraicClasses 2 := by
    rw [s.split]
    exact Submodule.sum_mem _ (fun i _ => (s.P.geometricAlgebraicClasses 2).smul_mem _
      (cupQ_algebraic 1 1 _ _ (hr i) (hr i)))
  have ht := cupQ_algebraic 2 s.k _ _ hp s.test_alg
  have he := CycleOperations.CM.Construction.rational_pushforward_algebraic
    DimensionPreserving.Construction.cycleClass_proper_pushforward s.π
    (map_isProper s.π) (2+s.k) (2+0) (by rw [s.dim]; omega) _ ht
  change pushQ s.π (2+s.k) (2+0) (by rw [s.dim]; omega)
    (cupQ s.P 2 s.k (pullQ s.π 2 a) s.test) ∈ Y.geometricAlgebraicClasses 2 at he
  rw [pushQ_projection s.π 2 s.k 0 (by rw [s.dim]; omega) hy,
    s.trace_eq, cupQ_even, map_smul] at he
  have hu : ComplexOperations.CM.Construction.evenCup ℚ (Betti.Scheme.schemePointSpace Y.toOver)
      2 0 a (UnitCap.cohomologyUnit Y) = a :=
    eq_of_heq (EvenAlgebra.CM.Construction.evenCup_one_right_heq (R := ℚ)
      (Betti.Scheme.schemePointSpace Y.toOver) 2 a)
  rw [hu] at he
  exact ((Y.geometricAlgebraicClasses 2).smul_mem_iff s.nonzero).mp he

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

theorem realized_from_roots (P : PeriodFrame T n) {A : Marked T 2} {X : Marked T 10}
    (ha : CurveMark A) (hx : CurveMark X)
    (a : KernelClass (space A) (space X))
    (s : RootSplitting (pairV (space A) (space X))
      (cast (congrArg (fun k => Even (pairV (space A) (space X)) k) A.dim) a))
    (h : MatchModuloDivisors P (space X) (kernelOn A X a) X.vector) :
    Realized A X (LinearEquiv.refl ℚ T) := by
  have hh : 2 ≤ (pairV (space A) (space X)).complexDimension := by
    rw [dim_pair]
    have hA : (space A).complexDimension = 2 := A.dim
    omega
  have aux : ∀ k (e : k = 2) (u : Even (pairV (space A) (space X)) k),
      RootSplitting (pairV (space A) (space X))
        (cast (congrArg (fun j => Even (pairV (space A) (space X)) j) e) u) →
      u ∈ (pairV (space A) (space X)).geometricAlgebraicClasses k := by
    intro k e u
    subst k
    exact root_splitting_algebraic hh
  obtain ⟨z, hz⟩ := aux _ A.dim a s
  apply realized_projected P (by decide) ha hx z
  have e : kernelClass (space A) (space X) z = a := hz
  rwa [e]

end OG10Bridge
