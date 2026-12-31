import CompositePeriod

/-! The paper only constructs the OG10 seed at maximum rank. Here the
general fibers can have a different coordinate space from the center.
The analytic chart and its cycle parameter spaces are inputs. -/
noncomputable section
namespace OG10Bridge

/-- Countable proper images, with the identity principle for each image.
This abstract specialization step uses the full Baire hypothesis. -/
theorem one_image_covers {Z : Type*} [TopologicalSpace Z] [BaireSpace Z] [Nonempty Z]
    (U : ℕ → Set Z) (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i))
    (C : ℕ → Set Z) (closed : ∀ i, IsClosed (C i))
    (identity : ∀ i, (interior (C i)).Nonempty → C i = Set.univ)
    (cover : ∀ t ∈ ⋂ i, U i, ∃ k, t ∈ C k) : ∃ k, C k = Set.univ := by
  by_contra hn
  have he (k : ℕ) : interior (C k) = ∅ := by
    by_contra h
    exact hn ⟨k, identity k (Set.nonempty_iff_ne_empty.mpr h)⟩
  have hot (k : ℕ) : IsOpen (U k ∩ (C k)ᶜ) := (ho k).inter (closed k).isOpen_compl
  have hdt (k : ℕ) : Dense (U k ∩ (C k)ᶜ) := by
    rw [dense_iff_inter_open]
    intro W hw hne
    obtain ⟨x, ⟨hx, hu⟩, hc⟩ := dense_iff_inter_open.mp
      (interior_eq_empty_iff_dense_compl.mp (he k)) (W ∩ U k) (hw.inter (ho k))
      (dense_iff_inter_open.mp (hd k) W hw hne)
    exact ⟨x, hx, hu, hc⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hot hdt).nonempty
  have h := Set.mem_iInter.mp hx
  obtain ⟨k, hk⟩ := cover x (Set.mem_iInter.mpr fun i => (h i).1)
  exact (h k).2 hk

def maxRank (p : ℕ) : ℕ := if p = 2 then 15 else if p = 3 then 11 else if p = 5 then 7 else 0
abbrev GeneralCoordinates (p : ℕ) := Fin (maxRank p) → ℚ

/-- Only asks for geometric data over the maximal-rank period domains. -/
def MaximalGeometry (p d : ℕ) (K3 : Marked (GeneralCoordinates p) 2 → Prop) : Prop :=
  ∀ A : Marked (GeneralCoordinates p) 2, K3 A → OG10.NormalData p d → locusEmbedding A p d →
    ∃ D : Placement K3 A p (maxRank p), ModuliTest D ∧ FixedTest D

theorem maximal_seed (p d : ℕ) (K3 : Marked (GeneralCoordinates p) 2 → Prop)
    (geo : MaximalGeometry p d K3)
    (iso : ∀ F S, K3 F → K3 S → IsometryInput F S)
    (A : Marked (GeneralCoordinates p) 2) (ha : K3 A) (hn : OG10.NormalData p d)
    (emb : locusEmbedding A p d) : Seed A K3 p := by
  obtain ⟨D, hm, hf⟩ := geo A ha hn emb
  exact seed_from_geometry D hm hf (iso A D.A ha D.moduliK3)

/-- The composite calculation can be used without proving a seed through
a marked tenfold. This is a separate route on the maximum-rank domain. -/
def MaximalComposite (p d : ℕ) (K3 : Marked (GeneralCoordinates p) 2 → Prop) : Prop :=
  ∀ A : Marked (GeneralCoordinates p) 2, K3 A → OG10.NormalData p d → locusEmbedding A p d →
    ∃ D : SurfacePlacement K3 A p (maxRank p), CompositeTest D

theorem maximal_realization (p d : ℕ) (hp : OG10.Allowed p d)
    (K3 : Marked (GeneralCoordinates p) 2 → Prop)
    (geo : MaximalGeometry p d K3 ∨ MaximalComposite p d K3)
    (iso : ∀ F S, K3 F → K3 S → IsometryInput F S)
    (A B : Marked (GeneralCoordinates p) 2) (ha : K3 A) (hb : K3 B)
    (e : locusEmbedding A p d) (R : OG10.Operator (GeneralCoordinates p))
    (hs : OG10.Sim A.q B.q p R) (hper : PeriodCompatible A B R) : Realized A B R := by
  rcases geo with g | g
  · exact theorem_one_bridge K3 A B ha hb p d hp e R hs hper (maximal_seed p d K3 g iso) iso
  · obtain ⟨D, test⟩ := g A ha (OG10.normal_data p d hp) e
    exact theorem_one_composite D test (iso A D.A ha D.moduliK3) B
      (iso D.F B D.fixedK3 hb) R hs hper

variable {T : Type} [AddCommGroup T] [Module ℚ T]

/-- Properness is used via closed images. Membership means that some
point on the chosen parameter space represents the required flat class.
No cycle on the central fiber is assumed to exist. -/
theorem theorem_one_spread (p d : ℕ) (hp : OG10.Allowed p d)
    (K3 : Marked (GeneralCoordinates p) 2 → Prop)
    (geo : MaximalGeometry p d K3 ∨ MaximalComposite p d K3)
    (iso : ∀ F S, K3 F → K3 S → IsometryInput F S)
    (S₁ S₂ : Marked T 2) (L : OG10.Operator T)
    {Z : Type} [TopologicalSpace Z] [BaireSpace Z] (center : Z)
    (U : ℕ → Set Z) (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i))
    (A B : (⋂ i, U i) → Marked (GeneralCoordinates p) 2)
    (R : (⋂ i, U i) → OG10.Operator (GeneralCoordinates p))
    (general : ∀ t, K3 (A t) ∧ K3 (B t) ∧ locusEmbedding (A t) p d ∧
      OG10.Sim (A t).q (B t).q p (R t) ∧ PeriodCompatible (A t) (B t) (R t))
    (H : ℕ → Type) [∀ k, TopologicalSpace (H k)] (π : ∀ k, H k → Z)
    (proper : ∀ k, IsClosedMap (π k))
    (analytic : ∀ k, (interior (Set.range (π k))).Nonempty → Set.range (π k) = Set.univ)
    (parameterize : ∀ t, Realized (A t) (B t) (R t) → ∃ k, t.val ∈ Set.range (π k))
    (specialize : ∀ k w, π k w = center → Realized S₁ S₂ L) :
    Realized S₁ S₂ L := by
  let : Nonempty Z := ⟨center⟩
  have cover (x : Z) (hx : x ∈ ⋂ i, U i) : ∃ k, x ∈ Set.range (π k) := by
    let t : (⋂ i, U i) := ⟨x, hx⟩
    obtain ⟨ha, hb, e, hs, hper⟩ := general t
    exact parameterize t (maximal_realization p d hp K3 geo iso (A t) (B t) ha hb e (R t) hs hper)
  obtain ⟨k, hk⟩ := one_image_covers U ho hd (fun k => Set.range (π k))
    (fun k => (proper k).isClosed_range) analytic cover
  obtain ⟨w, hw⟩ : center ∈ Set.range (π k) := by rw [hk]; trivial
  exact specialize k w hw

/-- An isometric embedding of the paper's form is forced to be injective
by nondegeneracy. This bounds the input rank independently of geometry. -/
theorem locus_rank_bound [FiniteDimensional ℚ T] (A : Marked T 2) (p d : ℕ)
    (h : locusEmbedding A p d) : Module.finrank ℚ T ≤ maxRank p := by
  obtain ⟨u, a, t, h⟩ := h
  rcases h with ⟨rfl, e, he⟩ | ⟨rfl, b, c, he⟩ | ⟨rfl, he⟩
  · let f := u.prod (a.prod (e.prod t))
    have hi : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      simp only [f, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hx
      apply A.nd.1
      intro y
      simp [he, u2, negA2, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    simpa [maxRank, Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi
  · let f := u.prod (a.prod (b.prod (c.prod t)))
    have hi : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      simp only [f, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hx
      apply A.nd.1
      intro y
      simp [he, u2, negA2, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    simpa [maxRank, Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi
  · let f := u.prod (a.prod t)
    have hi : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      simp only [f, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hx
      apply A.nd.1
      intro y
      simp [he, u2, negA2, hx.1, hx.2.1, hx.2.2]
    simpa [maxRank, Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

end OG10Bridge
