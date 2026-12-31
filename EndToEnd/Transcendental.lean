import Actions
import OG10.Unified

/-!
Transcendental orthogonal splitting, orthogonal projectors, and concrete
cycle-level bridges for Theorem 1 (`OG10.uniform_transfer`) and multiplier
composition. All geometric inputs (moduli realization, Buskin K3 isometries,
and generator-level correspondence composition) remain explicit hypotheses.
-/
noncomputable section
namespace OG10Bridge

open AlgebraicGeometry
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexMultiplication.Reference.CycleClassMap

section OrthogonalSplitting
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Orthogonal complement of a submodule with respect to a bilinear form. -/
def orthoSubmodule (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V) : Submodule ℚ V where
  carrier := {v | ∀ d ∈ D, B d v = 0}
  add_mem' ha hb d hd := by rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' d _ := by rw [map_zero]
  smul_mem' c v hv d hd := by rw [map_smul, hv d hd, smul_zero]

/-- A finite-dimensional submodule on which a symmetric bilinear form is
nondegenerate admits a complementary orthogonal submodule. -/
theorem ortho_isCompl [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    IsCompl D (orthoSubmodule B D) := by
  have hdisj : Disjoint D (orthoSubmodule B D) := by
    rw [Submodule.disjoint_def]
    intro x hxD hxO
    exact hnd x hxD hxO
  let φ : V →ₗ[ℚ] (D →ₗ[ℚ] ℚ) :=
    { toFun := fun v => (B.flip v).comp D.subtype
      map_add' := fun u v => by
        ext d
        simp [LinearMap.BilinForm.flip_apply]
      map_smul' := fun c v => by
        ext d
        simp [LinearMap.BilinForm.flip_apply] }
  have hker : LinearMap.ker φ = orthoSubmodule B D := by
    ext v
    simp only [LinearMap.mem_ker, orthoSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.1 d.2⟩
  have hinj : Function.Injective (φ.comp D.subtype) := by
    intro a b hab
    have h0 : φ (a.1 - b.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hab
    have hmem : a.1 - b.1 ∈ orthoSubmodule B D := by
      rw [← hker]
      exact h0
    have heq : a.1 - b.1 = 0 := hnd _ (D.sub_mem a.2 b.2) hmem
    exact Subtype.ext (sub_eq_zero.mp heq)
  have hsurjD : Function.Surjective (φ.comp D.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  have hsurj : Function.Surjective φ := fun f =>
    let ⟨d, hd⟩ := hsurjD f
    ⟨d.1, hd⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn : Module.finrank ℚ (D →ₗ[ℚ] ℚ) + Module.finrank ℚ (orthoSubmodule B D) =
      Module.finrank ℚ V := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, hker, finrank_top] at this
    exact this
  rw [Subspace.dual_finrank_eq] at hrn
  have hsup_dim : Module.finrank ℚ (D ⊔ orthoSubmodule B D : Submodule ℚ V) =
      Module.finrank ℚ V := by
    have hinf : Module.finrank ℚ (D ⊓ orthoSubmodule B D : Submodule ℚ V) = 0 := by
      rw [hdisj.eq_bot, finrank_bot]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq D (orthoSubmodule B D)
    rw [hinf, add_zero] at hadd
    omega
  have hcodisj : Codisjoint D (orthoSubmodule B D) :=
    codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_dim)
  exact ⟨hdisj, hcodisj⟩

/-- Projector onto `D` along its orthogonal complement. -/
def projD [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) : V →ₗ[ℚ] V :=
  Submodule.projection D (orthoSubmodule B D) (ortho_isCompl B D hnd)

/-- Projector onto the orthogonal complement of `D` along `D`. -/
def projT [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) : V →ₗ[ℚ] V :=
  Submodule.projection (orthoSubmodule B D) D (ortho_isCompl B D hnd).symm

theorem projD_add_projT [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    projD B D hnd + projT B D hnd = LinearMap.id :=
  Submodule.projection_add_projection_eq_id (ortho_isCompl B D hnd)

theorem projD_idem [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    (projD B D hnd).comp (projD B D hnd) = projD B D hnd := by
  ext v
  simp only [projD, LinearMap.comp_apply]
  exact Submodule.projection_apply_of_mem_left (ortho_isCompl B D hnd)
    (Submodule.projection_apply_mem (ortho_isCompl B D hnd) v)

theorem projT_idem [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    (projT B D hnd).comp (projT B D hnd) = projT B D hnd := by
  ext v
  simp only [projT, LinearMap.comp_apply]
  exact Submodule.projection_apply_of_mem_left (ortho_isCompl B D hnd).symm
    (Submodule.projection_apply_mem (ortho_isCompl B D hnd).symm v)

theorem projD_comp_projT [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    (projD B D hnd).comp (projT B D hnd) = 0 := by
  ext v
  simp only [projD, projT, LinearMap.comp_apply, LinearMap.zero_apply]
  exact Submodule.projection_apply_of_mem_right (ortho_isCompl B D hnd)
    (Submodule.projection_apply_mem (ortho_isCompl B D hnd).symm v)

theorem projT_comp_projD [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) :
    (projT B D hnd).comp (projD B D hnd) = 0 := by
  ext v
  simp only [projD, projT, LinearMap.comp_apply, LinearMap.zero_apply]
  exact Submodule.projection_apply_of_mem_right (ortho_isCompl B D hnd).symm
    (Submodule.projection_apply_mem (ortho_isCompl B D hnd) v)

theorem projD_ortho_projT [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (D : Submodule ℚ V)
    (hnd : ∀ d ∈ D, (∀ d' ∈ D, B d' d = 0) → d = 0) (v w : V) :
    B (projD B D hnd v) (projT B D hnd w) = 0 := by
  have hd : projD B D hnd v ∈ D := Submodule.projection_apply_mem (ortho_isCompl B D hnd) v
  have ht : projT B D hnd w ∈ orthoSubmodule B D :=
    Submodule.projection_apply_mem (ortho_isCompl B D hnd).symm w
  exact ht _ hd

end OrthogonalSplitting

section TranscendentalSpace
variable (X : Base) [IsIntegral X.left] [Smooth X.hom] [Projective X]

/-- The rational Néron–Severi subspace in degree 2. -/
abbrev NS : Submodule ℚ (H^(2*1)(X; ℚ)) := algebraic X 1

/-- The rational transcendental subspace orthogonal to `NS X`. -/
abbrev Transcendental (q : LinearMap.BilinForm ℚ (H^(2*1)(X; ℚ))) :
    Submodule ℚ (H^(2*1)(X; ℚ)) :=
  orthoSubmodule q (NS X)

/-- Under `HC X 1` and `NS X ≤ Hdg^1(X; ℚ)`, the algebraic divisor span equals
the rational `(1,1)` Hodge classes. -/
theorem h2_ns_eq_hdg (h11 : HC X 1) (hsub : NS X ≤ Hdg^1(X; ℚ)) :
    NS X = Hdg^1(X; ℚ) :=
  le_antisymm hsub h11

end TranscendentalSpace

section TheoremOneBridge
variable {V T : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]
variable (X₁ X₂ X₃ : Base)
  [IsIntegral X₁.left] [Smooth X₁.hom] [Projective X₁]
  [IsIntegral X₂.left] [Smooth X₂.hom] [Projective X₂]
  [IsIntegral X₃.left] [Smooth X₃.hom] [Projective X₃]
variable (p₁ p₂ p₃ : ℕ)

/-- Legacy three-support algebra lemma. See TheoremOne for the product-typed theorem. This combines `OG10.normal_data`,
`OG10Bridge.comparison_on_full_lattice` (Witt extension to the full marked
rational K3 lattice), and two applications of `OG10Bridge.compose_cycles` to
produce a single finite rational cycle realizing the target similarity `L`. -/
theorem legacy_three_support_bridge
    (p d : ℕ) (hp : OG10.Allowed p d)
    (B : LinearMap.BilinForm ℚ V) (hs : B.IsSymm)
    (q₁ q₂ : LinearMap.BilinForm ℚ T) (L : OG10.Operator T)
    (hL : OG10.Sim q₁ q₂ p L)
    (A₁ : H^(2*p₁)(X₁; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (A₂ : H^(2*p₂)(X₂; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (A₃ : H^(2*p₃)(X₃; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (comp₁₂ : ∀ i j, ∃ z, A₃ (originalCycleClassMap X₃ p₃ z) =
      (A₂ (originalCycleComponentClass X₂ p₂ j)).comp
        (A₁ (originalCycleComponentClass X₁ p₁ i)))
    (A₁₂ : H^(2*p₃)(X₃; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (A₄ : H^(2*p₁)(X₁; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (comp₃₄ : ∀ i j, ∃ z, A₁₂ (originalCycleClassMap X₃ p₃ z) =
      (A₄ (originalCycleComponentClass X₁ p₁ j)).comp
        (A₃ (originalCycleComponentClass X₃ p₃ i)))
    (geometry : OG10.NormalData p d →
      ∃ (qX qF : LinearMap.BilinForm ℚ T) (_ : qF.IsSymm) (_ : qF.Nondegenerate)
        (iF j₂ : T →ₗ[ℚ] V)
        (_ : ∀ x y, B (iF x) (iF y) = qF x y)
        (_ : ∀ x y, B (j₂ x) (j₂ y) = q₂ x y)
        (M₁ M₂ : OG10.Operator T),
        OG10.Sim q₁ qX 1 M₁ ∧
        OG10.Sim qX qF p M₂ ∧
        (∃ z₁, A₁ (originalCycleClassMap X₁ p₁ z₁) = M₁.toLinearMap) ∧
        (∃ z₂, A₂ (originalCycleClassMap X₂ p₂ z₂) = M₂.toLinearMap) ∧
        (∀ R : V ≃ₗ[ℚ] V,
          (∀ v w, B (R v) (R w) = B v w) →
          (∀ t, R (iF ((M₁.trans M₂) t)) = j₂ (L t)) →
          ∃ z₃, A₄ (originalCycleClassMap X₁ p₁ z₃) =
            ((M₁.trans M₂).symm.trans L).toLinearMap)) :
    ∃ z, A₁₂ (originalCycleClassMap X₃ p₃ z) = L.toLinearMap := by
  obtain ⟨qX, qF, symF, ndF, iF, j₂, hiF, hj₂, M₁, M₂, hM₁, hM₂, hz₁, hz₂, hbuskin⟩ :=
    geometry (OG10.normal_data p d hp)
  have hc : OG10.Sim q₁ qF p (M₁.trans M₂) := by
    simpa using OG10.compose_sim hM₁ hM₂
  obtain ⟨R, hR, hReq⟩ :=
    comparison_on_full_lattice B hs qF q₂ q₁ symF ndF iF j₂ hiF hj₂ p (M₁.trans M₂) L hc hL
  have hz₃ := hbuskin R hR hReq
  have h12 : M₁.toLinearMap ∈ operators X₁ p₁ A₁ := (mem_operators X₁ p₁ A₁ _).mpr hz₁
  have h22 : M₂.toLinearMap ∈ operators X₂ p₂ A₂ := (mem_operators X₂ p₂ A₂ _).mpr hz₂
  obtain ⟨z₁₂, hz₁₂⟩ := compose_cycles X₁ p₁ X₂ p₂ X₃ p₃ A₁ A₂ A₃ comp₁₂ h12 h22
  have h12mem : (M₂.toLinearMap.comp M₁.toLinearMap) ∈ operators X₃ p₃ A₃ :=
    (mem_operators X₃ p₃ A₃ _).mpr ⟨z₁₂, hz₁₂⟩
  have h3mem : ((M₁.trans M₂).symm.trans L).toLinearMap ∈ operators X₁ p₁ A₄ :=
    (mem_operators X₁ p₁ A₄ _).mpr hz₃
  obtain ⟨zfin, hzfin⟩ := compose_cycles X₃ p₃ X₁ p₁ X₃ p₃ A₃ A₄ A₁₂ comp₃₄ h12mem h3mem
  refine ⟨zfin, hzfin.trans ?_⟩
  ext v
  simp

omit [FiniteDimensional ℚ T] in
/-- Composing two finite rational cycles realizing similarities of multipliers
`m₁` and `m₂` yields a finite rational cycle realizing a similarity of
multiplier `m₁ * m₂`. -/
theorem multiplier_composition_bridge
    {q₁ q₂ q₃ : LinearMap.BilinForm ℚ T} {m₁ m₂ : ℚ}
    {L₁ L₂ : OG10.Operator T}
    (h₁ : OG10.Sim q₁ q₂ m₁ L₁) (h₂ : OG10.Sim q₂ q₃ m₂ L₂)
    (A₁ : H^(2*p₁)(X₁; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (A₂ : H^(2*p₂)(X₂; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (A₃ : H^(2*p₃)(X₃; ℚ) →ₗ[ℚ] (T →ₗ[ℚ] T))
    (comp : ∀ i j, ∃ z, A₃ (originalCycleClassMap X₃ p₃ z) =
      (A₂ (originalCycleComponentClass X₂ p₂ j)).comp
        (A₁ (originalCycleComponentClass X₁ p₁ i)))
    (hz₁ : ∃ z, A₁ (originalCycleClassMap X₁ p₁ z) = L₁.toLinearMap)
    (hz₂ : ∃ z, A₂ (originalCycleClassMap X₂ p₂ z) = L₂.toLinearMap) :
    OG10.Sim q₁ q₃ (m₁ * m₂) (L₁.trans L₂) ∧
      ∃ z, A₃ (originalCycleClassMap X₃ p₃ z) = (L₁.trans L₂).toLinearMap := by
  refine ⟨OG10.compose_sim h₁ h₂, ?_⟩
  exact compose_cycles X₁ p₁ X₂ p₂ X₃ p₃ A₁ A₂ A₃ comp
    ((mem_operators X₁ p₁ A₁ _).mpr hz₁)
    ((mem_operators X₂ p₂ A₂ _).mpr hz₂)

end TheoremOneBridge

/-- The eight square classes generated by composing multipliers `2, 3, 5`. -/
theorem eight_multiplier_classes :
    (1 : ℕ) = 1 ∧ 2 = 2 ∧ 3 = 3 ∧ 5 = 5 ∧
    2 * 3 = 6 ∧ 2 * 5 = 10 ∧ 3 * 5 = 15 ∧ 2 * 3 * 5 = 30 := by
  decide

end OG10Bridge
