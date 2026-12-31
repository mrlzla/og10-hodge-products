import MukaiCharacter

/-! Feed the sheaf computation directly into the previously verified
Mukai action. No leading-character or graph-sum identity is an input. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

set_option backward.isDefEq.respectTransparency false

variable (S : Variety) (hs : S.complexDimension = 2)
variable [PathConnectedSpace S.analyticSpace]

include hs in
theorem quasi_mukai_external
    (T : BettiTransport (pairV S S)) (D : CartierChain (picProduct S))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ D)
    (s p : S.toOver ⟶ S.toOver) (graphs : OnOrbitGraphs S D s p)
    {M : SheafM (picProduct S).X} (fp : M.FP) {N : (picProduct S).X.Line} {ρ : ℕ}
    (test : QuasiTest bettiQ firstQ (picProduct S) (orbitK D) (G0.resolve _ (G0.mk fp)) N ρ)
    (d e h : Even S 1) (hd : d ∈ S.geometricAlgebraicClasses 1)
    (support : T.two (firstQ (picProduct S) D.L) =
      -(pullQ (leftV S S) 1 d + pullQ (rightV S S) 1 e))
    (base : T.two (firstQ (picProduct S) N) = pullQ (rightV S S) 1 h) :
    sheafCharacter S T fp - (ρ : ℚ) • orbitFour S hs s p d e ∈ ExternalTerms S := by
  rw [quasi_character_graph S hs T D pb low s p graphs fp test d e h support base,
    add_sub_cancel_left]
  exact twist_external S d e h hd

include hs in
theorem sheaf_mukai_three
    (T : BettiTransport (pairV S S)) (D : CartierChain (picProduct S))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ D)
    (s : S.toOver ⟶ S.toOver) (Z : Variety) (hz : Z.complexDimension = 0)
    (a : S.toOver ⟶ Z.toOver) (p : Z.toOver ⟶ S.toOver)
    (graphs : OnOrbitGraphs S D s (a ≫ p))
    {M : SheafM (picProduct S).X} (fp : M.FP) {N : (picProduct S).X.Line} {ρ : ℕ} (hr : ρ ≠ 0)
    (test : QuasiTest bettiQ firstQ (picProduct S) (orbitK D) (G0.resolve _ (G0.mk fp)) N ρ)
    (d e h : Even S 1) (hd : d ∈ S.geometricAlgebraicClasses 1)
    (support : T.two (firstQ (picProduct S) D.L) =
      -(pullQ (leftV S S) 1 d + pullQ (rightV S S) 1 e))
    (base : T.two (firstQ (picProduct S) N) = pullQ (rightV S S) 1 h)
    (u : Even S 1) (hu : KilledByCurves S u) (fixed : pullQ s 1 u = u) :
    actionFour S hs u ((ρ : ℚ)⁻¹ • sheafCharacter S T fp) = (3:ℚ) • u :=
  mukai_mod_external S hs s Z hz a p d e u hd hu fixed _ (by exact_mod_cast hr) _
    (quasi_mukai_external S hs T D pb low s (a ≫ p) graphs fp test d e h hd support base)

end OG10Bridge
