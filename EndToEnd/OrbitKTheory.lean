import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Intersection
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Splitting
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

/-! Codimension-two sections on a Cartier support. Use the actual
OpenAI sheaf, G₀, K₀ and resolution definitions. -/

variable {k : Type} [Field k] {Y : SchFT k}

theorem orbit_regular (hy : SP Y) : KRegular Y.X :=
  (CycleIntersection.assemblyStep.field Y hy.1 hy.sqp.2).regular

/-- x records the generic points of the six sections, allowing repeated
ones. L is the conormal line O(−C). No relation in K-theory is an input. -/
structure CartierChain (Y : SchFT k) where
  x : Fin 6 → Y.X
  codim : ∀ i, Order.coheight (x i) = 2
  L : Y.X.Line
  twist : Fin 6 → Y.X.Line
  M : Fin 7 → SheafM Y.X
  fp : ∀ i, (M i).FP
  cut : L.toMod.Hom (1 : Y.X.Line).toMod
  restrict : (1 : Y.X.Line).toMod.Hom (M 0)
  support : SES cut restrict
  step : ∀ i : Fin 6, (M i.castSucc).Hom (M i.succ)
  quotient : ∀ i : Fin 6, (M i.succ).Hom ((closedMod (pointIdeal (x i))).twist (twist i))
  exactStep : ∀ i, SES (step i) (quotient i)

def resolvedStage (D : CartierChain Y) (i : Fin 7) : K0 Y.X :=
  G0.resolve Y.X (G0.mk (D.fp i))

def orbitK (D : CartierChain Y) := resolvedStage D 6

theorem support_resolution (hy : SP Y) (D : CartierChain Y) :
    resolvedStage D 0 = K0.line 1 - K0.line D.L := by
  have he := G0.relation D.support D.L.vb.fp (1 : Y.X.Line).vb.fp (D.fp 0)
  have hc := congrArg (G0.resolve Y.X) he
  rw [map_add, (orbit_regular hy).resolve_vb, (orbit_regular hy).resolve_vb] at hc
  change K0.line 1 = K0.line D.L + resolvedStage D 0 at hc
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hc.symm)

theorem section_resolution (hy : SP Y) (D : CartierChain Y) (i : Fin 6) :
    resolvedStage D i.succ = resolvedStage D i.castSucc +
      K0.twist (D.twist i) (K0.prime (D.x i)) := by
  have he := G0.relation (D.exactStep i) (D.fp i.castSucc) (D.fp i.succ)
    ((closedMod_fp (pointIdeal (D.x i))).twist (D.twist i))
  have hc := congrArg (G0.resolve Y.X) he
  rw [map_add, ← G0.twist_mk, (orbit_regular hy).resolve_twist] at hc
  exact hc

theorem telescope_six {V : Type*} [AddCommGroup V] (f : Fin 7 → V) (g : Fin 6 → V)
    (h : ∀ i, f i.succ = f i.castSucc + g i) : f 6 = f 0 + ∑ i, g i := by
  have he (i : Fin 6) : g i = f i.succ - f i.castSucc := by rw [h]; abel
  simp only [Fin.sum_univ_six, he]
  change f 6 = f 0 + (f 1 - f 0 + (f 2 - f 1) + (f 3 - f 2) +
    (f 4 - f 3) + (f 5 - f 4) + (f 6 - f 5))
  abel

theorem orbitK_expansion (hy : SP Y) (D : CartierChain Y) :
    orbitK D = K0.line 1 - K0.line D.L +
      ∑ i, K0.twist (D.twist i) (K0.prime (D.x i)) := by
  rw [← support_resolution hy D]
  exact telescope_six (resolvedStage D) _ (section_resolution hy D)

/-- The given G₀ class is really recovered, even though G0.resolve
has a zero fallback on nonregular schemes. -/
theorem orbitK_forget (hy : SP Y) (D : CartierChain Y) :
    K0.forget Y.X (orbitK D) = G0.mk (D.fp 6) :=
  (orbit_regular hy).forget_resolve _

end OG10Bridge
