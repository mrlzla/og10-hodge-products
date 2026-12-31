import GraphPrime

/-! Compare the Chern character of a finitely presented sheaf with
the graph action. All geometric compatibility hypotheses are exposed. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

open OAI.AlgebraicGeometry.Cycles.Functoriality
set_option backward.isDefEq.respectTransparency false

abbrev bettiQ := OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.betti (RingHom.id ℂ) ℚ
abbrev firstQ := betti.c1 (RingHom.id ℂ) ℚ
abbrev picProduct (S : Variety) := finiteModel (pairV S S)
abbrev chFour (Y : SchFT ℂ) := bettiQ.g Y (2 * ↑(2:ℕ))

/-- The non-formal comparison still needed between the two Betti models.
The prime law must hold independently of the six sections. -/
structure BettiTransport (V : Variety) where
  two : bettiQ.g (finiteModel V) 2 →ₗ[ℚ] Even V 1
  four : chFour (finiteModel V) →ₗ[ℚ] Even V 2
  cup : ∀ a b, four (bettiQ.cup (finiteModel V)
      (show (2:ℤ)+2 = 2*↑(2:ℕ) by norm_num) a b) = cupQ V 1 1 (two a) (two b)
  prime : ∀ (x : V.carrier) (h : Order.coheight x = 2),
    four (bettiQ.cycle firstQ (finiteModel V) 2 (SFT.Cycles.prime x h)) = nativePrime V x h

variable (S : Variety) (hs : S.complexDimension = 2)

def sectionMaps (s p : S.toOver ⟶ S.toOver) : Fin 6 → (S.toOver ⟶ S.toOver) :=
  ![𝟙 S.toOver, s, s ≫ s, p, p, p]

/-- The point identification is scheme-theoretic, using the image of
the generic point. It is not a cohomology equality. -/
def OnOrbitGraphs (D : CartierChain (picProduct S)) (s p : S.toOver ⟶ S.toOver) : Prop :=
  ∀ i, D.x i = graphPoint S (sectionMaps S s p i)

include hs in
theorem six_prime_comparison [PathConnectedSpace S.analyticSpace]
    (T : BettiTransport (pairV S S)) (D : CartierChain (picProduct S))
    (s p : S.toOver ⟶ S.toOver) (graphs : OnOrbitGraphs S D s p) :
    T.four (∑ i, bettiQ.cycle firstQ (picProduct S) 2
      (SFT.Cycles.prime (D.x i) (D.codim i))) =
      graphFour S hs (𝟙 S.toOver) + graphFour S hs s + graphFour S hs (s ≫ s) +
        (3:ℚ) • graphFour S hs p := by
  have one (i : Fin 6) : T.four (bettiQ.cycle firstQ (picProduct S) 2
      (SFT.Cycles.prime (D.x i) (D.codim i))) = graphFour S hs (sectionMaps S s p i) := by
    refine (T.prime (D.x i) (D.codim i)).trans ?_
    have he (x : (pairV S S).carrier) (h : Order.coheight x = 2)
        (e : x = graphPoint S (sectionMaps S s p i)) :
        nativePrime (pairV S S) x h = graphFour S hs (sectionMaps S s p i) := by
      subst x
      exact graph_prime_eq S _ hs
    exact he _ _ (graphs i)
  rw [map_sum]
  simp only [one, Fin.sum_univ_six]
  change _ + graphFour S hs p + graphFour S hs p + graphFour S hs p = _
  rw [show (3:ℚ) = 1+1+1 by norm_num, add_smul,add_smul,one_smul]
  simp only [add_assoc]
  rfl

/-- An actual G₀ class of a finitely presented sheaf is resolved to K₀
on the same smooth projective scheme before applying ch₂. -/
def sheafCharacter (T : BettiTransport (pairV S S)) {M : SheafM (picProduct S).X}
    (fp : M.FP) : Even (pairV S S) 2 :=
  T.four (bettiQ.ch firstQ (picProduct S) 2 (G0.resolve _ (G0.mk fp)))

include hs in
theorem quasi_character_graph [PathConnectedSpace S.analyticSpace]
    (T : BettiTransport (pairV S S)) (D : CartierChain (picProduct S))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ D)
    (s p : S.toOver ⟶ S.toOver) (graphs : OnOrbitGraphs S D s p)
    {M : SheafM (picProduct S).X} (fp : M.FP) {N : (picProduct S).X.Line} {ρ : ℕ}
    (test : QuasiTest bettiQ firstQ (picProduct S) (orbitK D) (G0.resolve _ (G0.mk fp)) N ρ)
    (d e h : Even S 1)
    (support : T.two (firstQ (picProduct S) D.L) =
      -(pullQ (leftV S S) 1 d + pullQ (rightV S S) 1 e))
    (base : T.two (firstQ (picProduct S) N) = pullQ (rightV S S) 1 h) :
    sheafCharacter S T fp = (ρ : ℚ) • orbitFour S hs s p d e +
      cupQ _ 1 1 (pullQ (rightV S S) 1 h)
        (pullQ (leftV S S) 1 d + pullQ (rightV S S) 1 e) := by
  have eq := quasi_orbit_formula (finiteModel_sp (pairV S S)) D pb low test
  unfold sheafCharacter
  rw [eq, map_add, map_smul, map_add, six_prime_comparison S hs T D s p graphs,
    map_smul, T.cup, T.cup, map_neg, support, base, neg_neg]
  have neg (x : Even (pairV S S) 1) : cupQ _ 1 1 (-x) (-x) = cupQ _ 1 1 x x := by
    simp only [cupQ_even,map_neg,LinearMap.neg_apply,neg_neg]
  rw [neg]
  rfl

end OG10Bridge
