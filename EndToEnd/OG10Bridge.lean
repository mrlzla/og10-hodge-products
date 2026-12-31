import OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap
import OG10.Products
import OG10.Transport

/-!
A bridge from the OG10 linear algebra to the concrete algebraic cycle span.
This file does not import the CM theorem or assume a group law on a variety.
-/

noncomputable section
namespace OG10Bridge

open CategoryTheory AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap

abbrev Base := Over (Spec (.of ℂ))
abbrev Projective (X : Base) := OAI.AlgebraicGeometry.Foundations.ProjectiveSpaceIs.IsProjective X.hom

/- All instances are for genuine smooth integral projective schemes over C. -/
variable (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X] (p : ℕ)

abbrev algebraic :=
  OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint.algebraicCycleClassSpan X p

/-- The submodule underlying one codimension of the usual Hodge conjecture. -/
def HC : Prop := Hdg^p(X; ℚ) ≤ algebraic X p

/-- Output a finite rational combination of actual codimension-p points. -/
theorem hc_iff_finite :
    HC X p ↔ ∀ x ∈ Hdg^p(X; ℚ),
      ∃ z : OriginalCycleComponent X p →₀ ℚ, originalCycleClassMap X p z = x := by
  unfold HC algebraic
  rw [← range_originalCycleClassMap]
  rfl

theorem fundamental_mem (x : OriginalCycleComponent X p) :
    originalCycleComponentClass X p x ∈ algebraic X p := by
  unfold algebraic
  rw [originalCycleClassSpan_eq_span]
  exact Submodule.subset_span ⟨x, rfl⟩

/- This predicate means preservation of algebraic classes. It does not assert
that the operator itself is induced by a cycle. -/
variable (Y : Base) [IsIntegral Y.left] [Smooth Y.hom] [Projective Y] (q : ℕ)

def Preserves (f : H^(2*p)(X; ℚ) →ₗ[ℚ] H^(2*q)(Y; ℚ)) : Prop :=
  ∀ c : OriginalCycleComponent X p,
    f (originalCycleComponentClass X p c) ∈ algebraic Y q

theorem preserves_iff (f : H^(2*p)(X; ℚ) →ₗ[ℚ] H^(2*q)(Y; ℚ)) :
    Preserves X p Y q f ↔ algebraic X p ≤ (algebraic Y q).comap f := by
  constructor
  · intro h
    rw [show algebraic X p = _ from originalCycleClassSpan_eq_span X p]
    apply Submodule.span_le.mpr
    rintro a ⟨c,rfl⟩
    exact h c
  · intro h c
    exact h (fundamental_mem X p c)

variable (Z : Base) [IsIntegral Z.left] [Smooth Z.hom] [Projective Z] (r : ℕ)

theorem preserves_comp (f : H^(2*p)(X; ℚ) →ₗ[ℚ] H^(2*q)(Y; ℚ))
    (g : H^(2*q)(Y; ℚ) →ₗ[ℚ] H^(2*r)(Z; ℚ))
    (hf : Preserves X p Y q f) (hg : Preserves Y q Z r g) :
    Preserves X p Z r (g.comp f) := by
  intro c
  exact (preserves_iff Y q Z r g).mp hg (hf c)

/-- A split injection on Hodge classes and a retraction checked only on integral
subvarieties suffice to transfer the Hodge conjecture in one degree. -/
theorem transfer (i : H^(2*p)(X; ℚ) →ₗ[ℚ] H^(2*q)(Y; ℚ))
    (f : H^(2*q)(Y; ℚ) →ₗ[ℚ] H^(2*p)(X; ℚ))
    (hi : ∀ x ∈ Hdg^p(X; ℚ), i x ∈ Hdg^q(Y; ℚ))
    (split : ∀ x ∈ Hdg^p(X; ℚ), f (i x) = x)
    (hf : Preserves Y q X p f) (hy : HC Y q) : HC X p := by
  intro x hx
  have ha : f (i x) ∈ algebraic X p := (preserves_iff Y q X p f).mp hf (hy (hi x hx))
  rwa [split x hx] at ha

/-- A projected volume has a permutation action before passing to cohomology.
Two of its r entries in the same row give opposite images. -/
def VolumeImage {r n : ℕ} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (v : W)
    (row : Fin r → Fin n) (swap : Fin r → Fin r → W →ₗ[ℚ] W) : Prop :=
  (∀ i j, i ≠ j → swap i j v = -v) ∧
  (∀ i j, row i = row j → ∀ w, map (swap i j w) = map w)

omit [IsIntegral X.left] [Smooth X.hom] [Projective X] in
theorem kill_volume {r n : ℕ} {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (v : W)
    (row : Fin r → Fin n) (swap : Fin r → Fin r → W →ₗ[ℚ] W)
    (data : VolumeImage X p map v row swap) (lt : n < r) : map v = 0 := by
  apply OG10.row_cancellation lt row
  intro i j hij h
  exact (data.2 i j h v).symm.trans (by rw [data.1 i j hij, map_neg])

/-- Theorem 2 reduction. Input: an upstairs spanning theorem with cycle witnesses
for pairings, and row/alternation data for the remaining generators.
Output: membership in the actual sheaf-cohomology algebraic span. -/
theorem products {a b r : ℕ} (size : 2*a+b < r)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (map : W →ₗ[ℚ] H^(2*p)(X; ℚ)) (G : Set W)
    (gen : Hdg^p(X; ℚ) ≤ (Submodule.span ℚ G).map map)
    (kinds : ∀ v ∈ G,
      (∃ z, originalCycleClassMap X p z = map v) ∨
      ∃ (row : Fin r → Fin (2*a+b)) (swap : Fin r → Fin r → W →ₗ[ℚ] W),
        VolumeImage X p map v row swap) : HC X p := by
  apply gen.trans
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  intro v hv
  change map v ∈ algebraic X p
  rcases kinds v hv with h|⟨row,sw,h⟩
  · unfold algebraic
    rw [← range_originalCycleClassMap]
    exact h
  · rw [kill_volume X p map v row sw h size]
    exact Submodule.zero_mem _

end OG10Bridge
