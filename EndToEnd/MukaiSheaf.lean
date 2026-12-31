import MukaiAction
import QuasiFiltration
import OrbitLeading
import OrbitCentral

/-! The sheaf-to-graph comparison and a central numerical certificate.
The two projective spaces in the projectivity check use the same
underlying scheme. The Betti comparison is still an explicit input. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

set_option backward.isDefEq.respectTransparency false

def finiteArrow {V W : Variety} (f : V.toOver ⟶ W.toOver) : finiteModel V ⟶ finiteModel W :=
  ⟨f.left,f.w⟩

abbrev leftArrow (S : Variety) := finiteArrow (leftV S S)
abbrev rightArrow (S : Variety) := finiteArrow (rightV S S)

def nativeFirst (S : Variety) (T : BettiTransport S) (L : (finiteModel S).X.Line) :=
  T.two (firstQ (finiteModel S) L)

/-- Compatibility of first Chern classes on the two projections suffices. -/
structure ProductTransport (S : Variety) where
  src : BettiTransport S
  prod : BettiTransport (pairV S S)
  left : ∀ L, prod.two (bettiQ.pull (leftArrow S) 2 (firstQ (finiteModel S) L)) =
    pullQ (leftV S S) 1 (nativeFirst S src L)
  right : ∀ L, prod.two (bettiQ.pull (rightArrow S) 2 (firstQ (finiteModel S) L)) =
    pullQ (rightV S S) 1 (nativeFirst S src L)
  algebraic : ∀ L, nativeFirst S src L ∈ S.geometricAlgebraicClasses 1

variable {S : Variety}

theorem external_conormal (T : ProductTransport S) (pb : bettiQ.BundleFormula firstQ SP)
    (L : (picProduct S).X.Line) (D E : (finiteModel S).X.Line)
    (h : L.Isomorphic (((leftArrow S).hom.lineMap D * (rightArrow S).hom.lineMap E)⁻¹)) :
    T.prod.two (firstQ (picProduct S) L) =
      -(pullQ (leftV S S) 1 (nativeFirst S T.src D) + pullQ (rightV S S) 1 (nativeFirst S T.src E)) := by
  have hp := finiteModel_sp (pairV S S)
  have he (N : (picProduct S).X.Line) :
      firstQ (picProduct S) N⁻¹ = - firstQ (picProduct S) N := by
    apply eq_neg_of_add_eq_zero_left
    rw [← pb.mul hp,inv_mul_cancel,firstChern_trivial hp pb]
  rw [pb.iso hp h,he,pb.mul hp,← pb.pull hp (finiteModel_sp S) (leftArrow S),
    ← pb.pull hp (finiteModel_sp S) (rightArrow S),map_neg,map_add,T.left,T.right]

theorem external_determinant (T : ProductTransport S) (pb : bettiQ.BundleFormula firstQ SP)
    (N : (picProduct S).X.Line) (H : (finiteModel S).X.Line)
    (h : N.Isomorphic ((rightArrow S).hom.lineMap H)) :
    T.prod.two (firstQ (picProduct S) N) = pullQ (rightV S S) 1 (nativeFirst S T.src H) := by
  have hp := finiteModel_sp (pairV S S)
  rw [pb.iso hp h,← pb.pull hp (finiteModel_sp S) (rightArrow S),T.right]

/-- A projective realization of the orbit family. The six increments are
short exact sequences of sheaves. On a flat cover the tested sheaf has
a filtration by base twists. No degree-four formula is required. -/
structure OrbitFamily (S : Variety) (s p : S.toOver ⟶ S.toOver) where
  chain : CartierChain (picProduct S)
  graphs : OnOrbitGraphs S chain s p
  D : (finiteModel S).X.Line
  E : (finiteModel S).X.Line
  H : (finiteModel S).X.Line
  conormal : chain.L.Isomorphic (((leftArrow S).hom.lineMap D * (rightArrow S).hom.lineMap E)⁻¹)
  M : SheafM (picProduct S).X
  fp : M.FP
  ρ : ℕ
  nonzero : ρ ≠ 0
  Z : SchFT ℂ
  projective : SP Z
  f : Z ⟶ picProduct S
  flat : Flat f.hom
  detect : Function.Injective (bettiQ.pull f (2*↑(2:ℕ)))
  roots : Fin ρ → Z.X.Line
  determinant : (f.hom.lineMap ((rightArrow S).hom.lineMap H)).Isomorphic (∏ i, roots i)
  filtration : QuasiFiltration chain M f roots

variable {s p : S.toOver ⟶ S.toOver}

def familyTest (G : OrbitFamily S s p) (pb : bettiQ.BundleFormula firstQ SP) :
    QuasiTest bettiQ firstQ (picProduct S) (orbitK G.chain) (G0.resolve _ (G0.mk G.fp))
      ((rightArrow S).hom.lineMap G.H) G.ρ := by
  let := G.flat
  exact quasiTest_of_filtration (finiteModel_sp _) G.projective G.chain pb G.fp G.f
    G.detect G.roots _ G.determinant G.filtration

theorem family_leading [PathConnectedSpace S.analyticSpace] (hs : S.complexDimension = 2)
    (G : OrbitFamily S s p) (T : ProductTransport S)
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ G.chain) :
    sheafCharacter S T.prod G.fp - (G.ρ : ℚ) •
      orbitFour S hs s p (nativeFirst S T.src G.D) (nativeFirst S T.src G.E) ∈ ExternalTerms S := by
  have hp := finiteModel_sp (pairV S S)
  have hb : T.prod.two (firstQ (picProduct S) ((rightArrow S).hom.lineMap G.H)) =
      pullQ (rightV S S) 1 (nativeFirst S T.src G.H) := by
    rw [← pb.pull hp (finiteModel_sp S) (rightArrow S),T.right]
  exact quasi_mukai_external S hs T.prod G.chain pb low s p G.graphs G.fp (familyTest G pb)
    _ _ _ (T.algebraic G.D) (external_conormal T pb G.chain.L G.D G.E G.conormal) hb

theorem family_mukai_three [PathConnectedSpace S.analyticSpace] (hs : S.complexDimension = 2)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (a : S.toOver ⟶ Z.toOver) (P : Z.toOver ⟶ S.toOver)
    (G : OrbitFamily S s (a ≫ P)) (T : ProductTransport S)
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ G.chain)
    (u : Even S 1) (hu : KilledByCurves S u) (fixed : pullQ s 1 u = u) :
    actionFour S hs u ((G.ρ : ℚ)⁻¹ • sheafCharacter S T.prod G.fp) = (3:ℚ) • u :=
  mukai_mod_external S hs s Z hz a P _ _ u (T.algebraic G.D) hu fixed _
    (by exact_mod_cast G.nonzero) _ (family_leading hs G T pb low)

end OG10Bridge
