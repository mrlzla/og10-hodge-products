import Geometric
import Lefschetz

/-! A geometric formula for codimension-two kernels. All constructions
are on smooth integral projective schemes. The application to a sheaf
requires identifying the appropriate projective bundles and period.
-/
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


variable (Y : Variety)

/-- Geometric input for the Segre formula. For a quotient projectivization
of a rank k+1 vector bundle the class is c₁(O(1)). The construction works
for arbitrary proper maps of this relative dimension. -/
structure SegreData (Y : Variety) where
  P : Variety
  π : P.toOver ⟶ Y.toOver
  k : ℕ
  dim : P.complexDimension = Y.complexDimension + k
  ξ : Even P 1
  hodge : P.IsRationalHodgeClass 1 ξ

def divPower (ξ : Even Y 1) : (m : ℕ) → Even Y m
  | 0 => UnitCap.cohomologyUnit Y
  | m + 1 => cupQ Y m 1 (divPower ξ m) ξ

theorem divPower_algebraic (ξ : Even Y 1) (h : Y.IsRationalHodgeClass 1 ξ) (m : ℕ) :
    divPower Y ξ m ∈ Y.geometricAlgebraicClasses m := by
  induction m with
  | zero => exact ⟨fullCycle Y, fullCycle_class Y⟩
  | succ m ih =>
    exact cupQ_algebraic m 1 _ _ ih
      (HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional Y ξ h)

variable {Y}
def segreTerm (s : SegreData Y) (r : ℕ) : Even Y r :=
  pushQ s.π (s.k+r) r (by rw [s.dim]; omega) (divPower s.P s.ξ (s.k+r))

theorem segreTerm_algebraic (s : SegreData Y) (r : ℕ) :
    segreTerm s r ∈ Y.geometricAlgebraicClasses r :=
  CycleOperations.CM.Construction.rational_pushforward_algebraic
    DimensionPreserving.Construction.cycleClass_proper_pushforward
    s.π (map_isProper s.π) (s.k+r) r (by rw [s.dim]; omega) _
    (divPower_algebraic s.P s.ξ s.hodge (s.k+r))

/-- For quotient projective bundles the expression is
(c₁² − c₂) − c₁²/2. This definition does not assume a comparison
with any separate library of Chern classes. -/
def segreExpression (s : SegreData Y) : Even Y 2 :=
  segreTerm s 2 - (1/2 : ℚ) • cupQ Y 1 1 (segreTerm s 1) (segreTerm s 1)

theorem segreExpression_algebraic (s : SegreData Y) :
    segreExpression s ∈ Y.geometricAlgebraicClasses 2 :=
  (Y.geometricAlgebraicClasses 2).sub_mem (segreTerm_algebraic s 2)
    ((Y.geometricAlgebraicClasses 2).smul_mem _ (cupQ_algebraic 1 1 _ _
      (segreTerm_algebraic s 1) (segreTerm_algebraic s 1)))

/-- Finite virtual sums allow signs and rational similitude factors. -/
def virtualSegre (s : SegreData Y →₀ ℚ) : Even Y 2 :=
  s.sum fun d r => r • segreExpression d

theorem virtualSegre_algebraic (s : SegreData Y →₀ ℚ) :
    virtualSegre s ∈ Y.geometricAlgebraicClasses 2 := by
  unfold virtualSegre Finsupp.sum
  exact Submodule.sum_mem _ (fun d _ =>
    (Y.geometricAlgebraicClasses 2).smul_mem _ (segreExpression_algebraic d))

def surfaceClass (A X : Variety) (h : A.complexDimension = 2)
    (s : SegreData (pairV A X) →₀ ℚ) : KernelClass A X :=
  cast (congrArg (fun n => Even (pairV A X) n) h.symm) (virtualSegre s)

theorem surfaceKernel (A X : Variety) (h : A.complexDimension = 2)
    (s : SegreData (pairV A X) →₀ ℚ) :
    ∃ z : KernelCycle A X, kernelClass A X z = surfaceClass A X h s := by
  have aux : ∀ (n : ℕ) (e : 2 = n),
      cast (congrArg (fun i => Even (pairV A X) i) e) (virtualSegre s) ∈
        (pairV A X).geometricAlgebraicClasses n := by
    intro n e
    subst n
    exact virtualSegre_algebraic s
  exact aux _ h.symm

end OG10Bridge
