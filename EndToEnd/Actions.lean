import OG10Bridge
import Witt

/-!
Correspondence calculus relative to a cohomological action. The subvarieties
and their cycle classes are the actual geometric ones in the OAI development.
The maps acting on transcendental spaces and the generator-level projection
formula are still inputs. The Hodge predicate on a full isometry is an input.
-/
noncomputable section
namespace OG10Bridge
open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap

section Composition
variable {T U V : Type*} [AddCommGroup T] [Module ℚ T]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
variable (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X] (p : ℕ)

/-- All operators induced by rational cycles through a specified linear action.
X is intended to be a product, p the codimension of the correspondence. -/
def operators (act : H^(2*p)(X; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] U)) :
    Submodule ℚ (T →ₗ[ℚ] U) :=
  (algebraic X p).map act

theorem mem_operators (act : H^(2*p)(X; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] U))
    (f : T →ₗ[ℚ] U) :
    f ∈ operators X p act ↔
      ∃ z, act (originalCycleClassMap X p z) = f := by
  unfold operators algebraic
  rw [← range_originalCycleClassMap]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨z,rfl⟩,rfl⟩

theorem operators_span (act : H^(2*p)(X; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] U)) :
    operators X p act =
      Submodule.span ℚ (Set.range (fun c => act (originalCycleComponentClass X p c))) := by
  unfold operators algebraic
  rw [originalCycleClassSpan_eq_span, Submodule.map_span, ← Set.range_comp]
  rfl

variable (Y : Base) [IsIntegral Y.left] [Smooth Y.hom] [Projective Y] (q : ℕ)
variable (Z : Base) [IsIntegral Z.left] [Smooth Z.hom] [Projective Z] (r : ℕ)

/-- It suffices to realize composition on pairs of irreducible supports.
The result gives an actual finitely supported rational cycle on Z. -/
theorem compose_cycles
    (A : H^(2*p)(X; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] U))
    (B : H^(2*q)(Y; ℚ) →ₗ[ℚ] (U →ₗ[ℚ] V))
    (C : H^(2*r)(Z; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] V))
    (base : ∀ i j, ∃ z, C (originalCycleClassMap Z r z) =
      (B (originalCycleComponentClass Y q j)).comp (A (originalCycleComponentClass X p i)))
    {f : T →ₗ[ℚ] U} {g : U →ₗ[ℚ] V}
    (hf : f ∈ operators X p A) (hg : g ∈ operators Y q B) :
    ∃ z, C (originalCycleClassMap Z r z) = g.comp f := by
  apply (mem_operators Z r C _).mp
  rw [operators_span] at hf hg
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨j,rfl⟩ := h
      exact (mem_operators Z r C _).mpr (base i j)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [LinearMap.add_comp]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [LinearMap.smul_comp]
      exact Submodule.smul_mem _ a hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [LinearMap.comp_smul]
    exact Submodule.smul_mem _ a hx
end Composition

section Similarities
variable {V T : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

/-- At the last step of the similarity proof, extend the comparison from
the transcendental coordinates to the whole marked rational K3 lattice. -/
theorem comparison_on_full_lattice (B : LinearMap.BilinForm ℚ V) (hs : B.IsSymm)
    (qF qT q₁ : LinearMap.BilinForm ℚ T) (sym : qF.IsSymm) (nd : qF.Nondegenerate)
    (i j : T →ₗ[ℚ] V) (hi : ∀ x y, B (i x) (i y) = qF x y)
    (hj : ∀ x y, B (j x) (j y) = qT x y)
    (p : ℚ) (C L : OG10.Operator T) (hc : OG10.Sim q₁ qF p C)
    (hl : OG10.Sim q₁ qT p L) :
    ∃ R : V ≃ₗ[ℚ] V, (∀ v w, B (R v) (R w) = B v w) ∧
      ∀ t, R (i (C t)) = j (L t) := by
  let f := C.symm.trans L
  have cmp : OG10.Sim qF qT 1 f := OG10.cancel_sim hc hl
  obtain ⟨R,hr,he⟩ := OG10.Witt.extend B hs qF sym nd i (j.comp f.toLinearMap) hi
    (fun x y => (hj (f x) (f y)).trans (by simpa using cmp x y))
  exact ⟨R, hr, fun t => by simpa [f] using he (C t)⟩
end Similarities
end OG10Bridge
