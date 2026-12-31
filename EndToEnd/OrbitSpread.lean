import OrbitCentral
import Specialization

/-! Specialization along a chart. The order-three input is only needed
on its designated very general fibers. Neither a genericity assumption
on the endomorphism algebra nor a precomputed composite is used. -/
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


abbrev Eleven := GeneralCoordinates 3

theorem eleven_rank : Module.finrank ℚ Eleven = 11 := by
  simp [Eleven, GeneralCoordinates, maxRank]

/-- Geometric obligations at one maximal-rank source. The target of
Theorem 1 is absent. The marked fixed surface does not need a prescribed
period alignment or a multiplier relating it to the source. -/
def PlacedThree (K3 : Marked Eleven 2 → Prop) (C : CentralThree)
    (S : Marked Eleven 2) : Prop :=
  ∃ (A F : Marked Eleven 2) (u : OG10.Operator Eleven),
    K3 A ∧ K3 F ∧ CurveMark A ∧ CurveMark F ∧ CupNormalized F ∧
    OG10.Sim S.q A.q 1 u ∧ PeriodCompatible S A u ∧
    (∃ P : PeriodFrame Eleven 11, HasPeriod P A) ∧
    Module.finrank ℂ ((space F).pureBettiSubspace 2 0) = 1 ∧ Nonempty (ChartData C A F)

theorem maximal_three (K3 : Marked Eleven 2 → Prop) (C : CentralThree)
    (S₁ S₂ : Marked Eleven 2) (h₁ : K3 S₁) (h₂ : K3 S₂)
    (iso : ∀ F S, K3 F → K3 S → IsometryInput F S)
    (geo : PlacedThree K3 C S₁) (L : OG10.Operator Eleven)
    (hs : OG10.Sim S₁.q S₂.q 3 L) (hp : PeriodCompatible S₁ S₂ L) : Realized S₁ S₂ L := by
  obtain ⟨A,F,u,ka,kf,ha,hf,norm,hu,pu,⟨P,pa⟩,line,⟨H⟩⟩ := geo
  let : Nontrivial Eleven := inferInstanceAs (Nontrivial (Fin 11 → ℚ))
  exact theorem_one_three_chart H ha hf norm P pa line S₁ S₂ u hu pu
    (iso S₁ A h₁ ka) (iso F S₂ kf h₂) L hs hp

variable {T : Type} [AddCommGroup T] [Module ℚ T]

/-- The Baire argument still requires actual period-chart and proper
parameter-space data with the indicated specialization property. -/
theorem theorem_one_three_spread (d : ℕ) (hd : 0 < d)
    (K3 : Marked Eleven 2 → Prop) (C : CentralThree)
    (iso : ∀ F S, K3 F → K3 S → IsometryInput F S)
    (S₁ S₂ : Marked T 2) (L : OG10.Operator T)
    {Z : Type} [TopologicalSpace Z] [BaireSpace Z] (center : Z)
    (U : ℕ → Set Z) (op : ∀ i, IsOpen (U i)) (dense : ∀ i, Dense (U i))
    (A B : (⋂ i, U i) → Marked Eleven 2)
    (R : (⋂ i, U i) → OG10.Operator Eleven)
    (general : ∀ t, K3 (A t) ∧ K3 (B t) ∧ locusEmbedding (A t) 3 d ∧
      OG10.Sim (A t).q (B t).q 3 (R t) ∧ PeriodCompatible (A t) (B t) (R t))
    (geo : ∀ t, OG10.NormalData 3 d → locusEmbedding (A t) 3 d → PlacedThree K3 C (A t))
    (H : ℕ → Type) [∀ k, TopologicalSpace (H k)] (π : ∀ k, H k → Z)
    (proper : ∀ k, IsClosedMap (π k))
    (analytic : ∀ k, (interior (Set.range (π k))).Nonempty → Set.range (π k) = Set.univ)
    (parameterize : ∀ t, Realized (A t) (B t) (R t) → ∃ k, t.val ∈ Set.range (π k))
    (specialize : ∀ k w, π k w = center → Realized S₁ S₂ L) :
    Realized S₁ S₂ L := by
  let : Nonempty Z := ⟨center⟩
  have hn := OG10.normal_data 3 d (Or.inr (Or.inl ⟨rfl,hd⟩))
  have cover (x : Z) (hx : x ∈ ⋂ i, U i) : ∃ k, x ∈ Set.range (π k) := by
    let t : (⋂ i, U i) := ⟨x,hx⟩
    obtain ⟨ha,hb,e,hs,hper⟩ := general t
    exact parameterize t (maximal_three K3 C _ _ ha hb iso (geo t hn e) _ hs hper)
  obtain ⟨k,hk⟩ := one_image_covers U op dense (fun k => Set.range (π k))
    (fun k => (proper k).isClosed_range) analytic cover
  obtain ⟨w,hw⟩ : center ∈ Set.range (π k) := by rw [hk]; trivial
  exact specialize k w hw

end OG10Bridge
