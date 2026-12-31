import MukaiSupport
import OrbitDivisor
import OrbitAlgebra

/-! The central-fiber graph formula as an actual rational cycle class.
No sheaf moduli space is assumed by the construction of this cycle. -/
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


variable (S : Variety)

def graphFour (hs : S.complexDimension = 2) (f : S.toOver ⟶ S.toOver) : Even (pairV S S) 2 :=
  degreeFour S hs (kernelClass S S (resolvedKernel f (𝟙 S.toOver) rfl))

def orbitFour (hs : S.complexDimension = 2) (s k : S.toOver ⟶ S.toOver) (D E : Even S 1) :
    Even (pairV S S) 2 :=
  graphFour S hs (𝟙 S.toOver) + graphFour S hs s + graphFour S hs (s ≫ s) +
    (3 : ℚ) • graphFour S hs k + (-1/2 : ℚ) • externalSquare S D E

variable (hs : S.complexDimension = 2)
include hs

theorem graphFour_algebraic (f : S.toOver ⟶ S.toOver) :
    graphFour S hs f ∈ (pairV S S).geometricAlgebraicClasses 2 := by
  have aux : ∀ (n : ℕ) (e : n = 2) (a : Even (pairV S S) n),
      a ∈ (pairV S S).geometricAlgebraicClasses n →
      cast (congrArg (fun k => Even (pairV S S) k) e) a ∈
        (pairV S S).geometricAlgebraicClasses 2 := by
    intro n e
    subst n
    exact fun _ h => h
  exact aux _ hs _ ⟨resolvedKernel f (𝟙 S.toOver) rfl, rfl⟩

theorem orbitFour_cycle (s k : S.toOver ⟶ S.toOver) (D E : Even S 1)
    (hd : D ∈ S.geometricAlgebraicClasses 1) (he : E ∈ S.geometricAlgebraicClasses 1) :
    ∃ z : RatCycle (pairV S S) 2, (pairV S S).geometricCycleClassMap 2 z = orbitFour S hs s k D E := by
  let G := (pairV S S).geometricAlgebraicClasses 2
  have a := ((pairV S S).geometricAlgebraicClasses 1).add_mem
    (pullQ_algebraic (leftV S S) 1 D hd) (pullQ_algebraic (rightV S S) 1 E he)
  have sup : externalSquare S D E ∈ G := cupQ_algebraic 1 1 _ _ a a
  change orbitFour S hs s k D E ∈ G
  exact G.add_mem (G.add_mem (G.add_mem (G.add_mem
    (graphFour_algebraic S hs (𝟙 S.toOver)) (graphFour_algebraic S hs s))
    (graphFour_algebraic S hs (s ≫ s))) (G.smul_mem (3:ℚ) (graphFour_algebraic S hs k)))
    (G.smul_mem (-1/2:ℚ) sup)

theorem graphFour_action (f : S.toOver ⟶ S.toOver) (u : Even S 1) :
    actionFour S hs u (graphFour S hs f) = pullQ f 1 u := by
  rw [graphFour, actionFour_agrees, transpose_graph_action _ (by omega)]

omit hs in
theorem constant_graph_vanishes (Z : Variety) (hz : Z.complexDimension = 0)
    (e : S.toOver ⟶ Z.toOver) (p : Z.toOver ⟶ S.toOver) (u : Even S 1) :
    pullQ (X := S) (Y := S) (e ≫ p) 1 u = 0 := by
  rw [← pullQ_comp (X := S) (Y := Z) (Z := S) e p]
  have h := Z.rationalCohomology_eq_zero_of_dimension_lt 2 (by omega) (pullQ p 1 u)
  rw [h]
  exact map_zero _

theorem orbitFour_action [PathConnectedSpace S.analyticSpace]
    (s : S.toOver ⟶ S.toOver) (Z : Variety) (hz : Z.complexDimension = 0)
    (e : S.toOver ⟶ Z.toOver) (p : Z.toOver ⟶ S.toOver)
    (D E u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1)
    (hu : KilledByCurves S u) (fixed : pullQ s 1 u = u) :
    actionFour S hs u (orbitFour S hs s (e ≫ p) D E) = (3:ℚ) • u := by
  have hi : pullQ (X := S) (Y := S) (𝟙 S.toOver) 1 u = u :=
    CupPullback.CM.Construction.scheme_pullback_id _ _ _
  have hss : pullQ (X := S) (Y := S) (s ≫ s) 1 u = u := by
    rw [← pullQ_comp (X := S) (Y := S) (Z := S) s s, fixed, fixed]
  unfold orbitFour
  rw [map_add, support_correction_zero S hs D E u hd hu, map_add, map_add, map_add, map_smul,
    graphFour_action, graphFour_action, graphFour_action, graphFour_action, hi, fixed, hss,
    constant_graph_vanishes S Z hz e p, smul_zero, add_zero, add_zero]
  rw [show (3:ℚ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]

/-- This is the similitude normalization for an identified leading
Chern class. The equality identifying that class is a geometric input. -/
theorem mukai_normalized [PathConnectedSpace S.analyticSpace]
    (s : S.toOver ⟶ S.toOver) (Z : Variety) (hz : Z.complexDimension = 0)
    (e : S.toOver ⟶ Z.toOver) (p : Z.toOver ⟶ S.toOver)
    (D E u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1)
    (hu : KilledByCurves S u) (fixed : pullQ s 1 u = u)
    (ρ : ℚ) (ne : ρ ≠ 0) (ch : Even (pairV S S) 2)
    (hch : ch = ρ • orbitFour S hs s (e ≫ p) D E) :
    actionFour S hs u (ρ⁻¹ • ch) = (3:ℚ) • u := by
  rw [hch, inv_smul_smul₀ ne, orbitFour_action S hs s Z hz e p D E u hd hu fixed]

end OG10Bridge
