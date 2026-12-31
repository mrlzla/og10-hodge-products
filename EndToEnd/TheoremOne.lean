import Composition
import Lefschetz

/-! Theorem 1 interface. The arithmetic, K3 similarity comparison and
composition stages are separate. K3/OG10 seed geometry and the isometry
realization theorem are external mathematical obligations. -/
noncomputable section
namespace OG10Bridge
open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint

attribute [-instance] OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.instTopologicalSpace

set_option maxHeartbeats 1500000
variable {T : Type} [AddCommGroup T] [Module ℚ T]

/-- Use the same topology instance as the singular-cohomology product maps. -/
abbrev NativeConnected (V : Variety) : Prop :=
  @PathConnectedSpace V.analyticSpace
    (OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints.instTopologicalSpace V.toOver)

def Marks (S : Base) [IsIntegral S.left] [Smooth S.hom] [Projective S]
    (q : LinearMap.BilinForm ℚ T) (v : T →ₗ[ℚ] Even (nativeVariety S) 1) : Prop :=
  ∃ (B : LinearMap.BilinForm ℚ (H^(2*1)(S; ℚ))) (e : T ≃ₗ[ℚ] Transcendental S B),
    (∀ x y, B (e x) (e y) = q x y) ∧ ∀ x, betti S 1 (v x) = e x

/-- A common rational coordinate space for the actual NS-orthogonal part
of degree two. The ambient pairing (intersection or Beauville–Bogomolov)
and its identification in coordinates are supplied by the marking. -/
structure Marked (T : Type) [AddCommGroup T] [Module ℚ T] (n : ℕ) where
  S : Base
  [integral : IsIntegral S.left]
  [smooth : Smooth S.hom]
  [projective : Projective S]
  dim : (nativeVariety S).complexDimension = n
  connected : NativeConnected (nativeVariety S)
  q : LinearMap.BilinForm ℚ T
  vector : T →ₗ[ℚ] Even (nativeVariety S) 1
  marking : Marks S q vector
  symm : q.IsSymm
  nd : q.Nondegenerate

attribute [instance] Marked.integral Marked.smooth Marked.projective
variable {i j l : ℕ}

abbrev space (M : Marked T i) := nativeVariety M.S
abbrev markedVector (M : Marked T i) := M.vector

/-- The same marking is an isometry onto the full orthogonal complement
of the native pure classes transported to the original cohomology. -/
theorem marked_orthogonal (M : Marked T i) :
    ∃ (B : LinearMap.BilinForm ℚ (H^(2*1)(M.S; ℚ)))
      (e : T ≃ₗ[ℚ] orthoSubmodule B (pure11 M.S)),
      (∀ x y, B (e x) (e y) = M.q x y) ∧
        ∀ x, betti M.S 1 (markedVector M x) = e x := by
  rw [← ns_eq_pure11]
  exact M.marking

def complexVector (M : Marked T i) (x : T) : (space M).complexCohomology 2 :=
  (space M).rationalCohomologyInclusion 2 (markedVector M x)

/-- Test the (2,0) piece on arbitrary complex linear combinations. -/
def periodTest (M : Marked T i) (n : ℕ) (c : Fin n → ℂ) (v : Fin n → T) : Prop :=
  (∑ k, c k • complexVector M (v k)) ∈
    (space M).pureBettiSubspace 2 0

def PeriodCompatible (M : Marked T i) (N : Marked T j) (L : OG10.Operator T) : Prop :=
  ∀ n c v, periodTest M n c v ↔ periodTest N n c (fun k => L (v k))

def Realized (M : Marked T i) (N : Marked T j) (L : OG10.Operator T) : Prop :=
  ∃ z : KernelCycle (space M) (space N), ∀ x,
    actH2 _ _ (kernelClass _ _ z) (markedVector M x) = markedVector N (L x)

theorem realized_trans {M : Marked T i} {N : Marked T j} {P : Marked T l}
    (hj : 1 ≤ j) (hl : 1 ≤ l) {L R : OG10.Operator T}
    (hL : Realized M N L) (hR : Realized N P R) : Realized M P (L.trans R) := by
  obtain ⟨z, hz⟩ := hL
  obtain ⟨w, hw⟩ := hR
  obtain ⟨v, hv⟩ := @compose_H2_cycles (space M) (space N) (space P)
    M.connected N.connected P.connected
    (N.dim.symm ▸ hj) (P.dim.symm ▸ hl) z w
  exact ⟨v, fun x => (hv _).trans (by rw [hz, hw]; rfl)⟩

/-- Coordinates for U² and negative A₂. E₈ over ℚ is the standard
eight-dimensional dot product by its full-rank realization in ℚ⁸. -/
def u2 (x y : Fin 4 → ℚ) :=
  x 0*y 1 + x 1*y 0 + x 2*y 3 + x 3*y 2

def negA2 (x y : Fin 2 → ℚ) :=
  x 0*y 1 + x 1*y 0 - 2*x 0*y 0 - 2*x 1*y 1

def locusEmbedding (M : Marked T 2) (p d : ℕ) : Prop :=
  ∃ (u : T →ₗ[ℚ] (Fin 4 → ℚ)) (a : T →ₗ[ℚ] (Fin 2 → ℚ)) (t : T →ₗ[ℚ] ℚ),
    (p = 2 ∧ ∃ e : T →ₗ[ℚ] (Fin 8 → ℚ), ∀ x y, M.q x y =
      u2 (u x) (u y) + negA2 (a x) (a y) - 2 * (∑ k, e x k * e y k) - 3*d*t x*t y) ∨
    (p = 3 ∧ ∃ b c : T →ₗ[ℚ] (Fin 2 → ℚ), ∀ x y, M.q x y =
      u2 (u x) (u y) + negA2 (a x) (a y) + negA2 (b x) (b y) + negA2 (c x) (c y) - d*t x*t y) ∨
    (p = 5 ∧ ∀ x y, M.q x y = u2 (u x) (u y) + negA2 (a x) (a y) - 3*d*t x*t y)

/-- Keep the K3 isometry input separate from the seed. It quantifies over
all period-compatible isometries, independently of the requested L. -/
def IsometryInput (F S₂ : Marked T 2) : Prop :=
  ∀ R : OG10.Operator T, OG10.Sim F.q S₂.q 1 R → PeriodCompatible F S₂ R → Realized F S₂ R

/-- The outstanding existence input involves no final correspondence. -/
def Seed (S₁ : Marked T 2) (K3 : Marked T 2 → Prop) (p : ℕ) : Prop :=
  ∃ (X : Marked T 10) (F : Marked T 2) (U W : OG10.Operator T),
    K3 F ∧ OG10.Sim S₁.q X.q 1 U ∧ OG10.Sim X.q F.q p W ∧
    PeriodCompatible S₁ X U ∧ PeriodCompatible X F W ∧
    Realized S₁ X U ∧ Realized X F W

/-- Relative version of Theorem 1. Both intermediate products and both
outputs are forced by the four varieties. The proof assumes neither
closure of realizations nor a generator-level composition law. -/
theorem theorem_one_bridge (K3 : Marked T 2 → Prop) (S₁ S₂ : Marked T 2)
    (h₁ : K3 S₁) (h₂ : K3 S₂) (p d : ℕ) (hp : OG10.Allowed p d)
    (emb : locusEmbedding S₁ p d) (L : OG10.Operator T)
    (sim : OG10.Sim S₁.q S₂.q p L) (period : PeriodCompatible S₁ S₂ L)
    (geometry : ∀ S : Marked T 2, K3 S → OG10.NormalData p d → locusEmbedding S p d → Seed S K3 p)
    (buskin : ∀ F S : Marked T 2, K3 F → K3 S → IsometryInput F S) :
    Realized S₁ S₂ L := by
  obtain ⟨X, F, U, W, hF, hu, hw, pu, pw, zu, zw⟩ :=
    geometry S₁ h₁ (OG10.normal_data p d hp) emb
  have hc : OG10.Sim S₁.q F.q p (U.trans W) := by simpa using OG10.compose_sim hu hw
  let R := (U.trans W).symm.trans L
  have pr : PeriodCompatible F S₂ R := by
    intro n c v
    let x := fun k => (U.trans W).symm (v k)
    have h : periodTest S₁ n c x ↔ periodTest F n c v := by
      have hh := (pu n c x).trans (pw n c (fun k => U (x k)))
      have e : (fun k => W (U (x k))) = v := funext fun k => (U.trans W).apply_symm_apply (v k)
      rwa [e] at hh
    exact h.symm.trans (period n c x)
  have zr := buskin F S₂ hF h₂ R (OG10.cancel_sim hc sim) pr
  have z := realized_trans (by decide) (by decide) (realized_trans (by decide) (by decide) zu zw) zr
  have eq : (U.trans W).trans R = L := by
    ext x
    exact congrArg L ((U.trans W).symm_apply_apply x)
  rwa [eq] at z

theorem marked_smul (M : Marked T i) (r : ℚ) (v : T) :
    markedVector M (r • v) = r • markedVector M v := by
  exact map_smul (markedVector M) r v

theorem period_smul (M : Marked T i) (n : ℕ) (c : Fin n → ℂ) (v : Fin n → T)
    (r : ℚ) (hr : r ≠ 0) :
    periodTest M n c (fun k => r • v k) ↔ periodTest M n c v := by
  have he : ∀ x, complexVector M (r • x) = (algebraMap ℚ ℂ r) • complexVector M x := by
    intro x
    unfold complexVector
    rw [marked_smul]
    exact map_smul ((space M).rationalCohomologyInclusion 2).hom r _
  unfold periodTest
  simp only [he, smul_comm _ (algebraMap ℚ ℂ r), ← Finset.smul_sum]
  exact ((space M).pureBettiSubspace 2 0).smul_mem_iff ((map_ne_zero (algebraMap ℚ ℂ)).mpr hr)

/-- The nonzero square multiples from the last sentence of Theorem 1. -/
theorem theorem_one_square (K3 : Marked T 2 → Prop) (S₁ S₂ : Marked T 2)
    (h₁ : K3 S₁) (h₂ : K3 S₂) (p d : ℕ) (hp : OG10.Allowed p d)
    (emb : locusEmbedding S₁ p d) (L : OG10.Operator T) (r : ℚ) (hr : r ≠ 0)
    (sim : OG10.Sim S₁.q S₂.q (p*r^2) L) (period : PeriodCompatible S₁ S₂ L)
    (geometry : ∀ S : Marked T 2, K3 S → OG10.NormalData p d → locusEmbedding S p d → Seed S K3 p)
    (buskin : ∀ F S : Marked T 2, K3 F → K3 S → IsometryInput F S) :
    Realized S₁ S₂ L := by
  let R := L.trans (LinearEquiv.smulOfNeZero ℚ T r⁻¹ (inv_ne_zero hr))
  have hs : OG10.Sim S₁.q S₂.q p R := by
    intro x y
    change S₂.q (r⁻¹ • L x) (r⁻¹ • L y) = _
    rw [map_smul S₂.q, LinearMap.smul_apply, map_smul, sim]
    simp only [smul_eq_mul]
    field_simp
  have hR : PeriodCompatible S₁ S₂ R := fun n c v =>
    (period n c v).trans (period_smul S₂ n c (fun k => L (v k)) r⁻¹ (inv_ne_zero hr)).symm
  obtain ⟨z, hz⟩ := theorem_one_bridge K3 S₁ S₂ h₁ h₂ p d hp emb R hs hR geometry buskin
  refine ⟨r • z, ?_⟩
  intro x
  have he : kernelClass (space S₁) (space S₂) (r • z) =
      r • kernelClass (space S₁) (space S₂) z := map_smul _ _ _
  rw [he, act_smul, hz, ← marked_smul]
  exact congrArg (markedVector S₂) (smul_inv_smul₀ hr (L x))

end OG10Bridge
