import OG10Bridge

/-! Complex conjugation fixes the original rational comparison map.
Proof follows the constant-sheaf naturality argument in OAI.Hodge.Filtration. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
open OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint
open scoped OAI.AlgebraicGeometry.Hodge.Filtration.ComplexPoint
variable (X : Base)

theorem rational_conj_sheaf :
    fieldToComplexConstantSheaf ℚ X ≫ conjConstantComplexSheaf X =
    fieldToComplexConstantSheaf ℚ X := by
  let sheafify := presheafToSheaf
    (Opens.grothendieckTopology (OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))
    AddCommGrpCat
  let constP := Functor.const (Opens (OAI.AlgebraicGeometry.ComplexPoint.Basic.ComplexSchemePoint X))ᵒᵖ
    (C := AddCommGrpCat)
  let m := constP.map (AddCommGrpCat.ofHom (algebraMap ℚ ℂ).toAddMonoidHom)
  have he : m ≫ conjConstantComplexPresheaf X = m := by
    ext U x
    change (starRingEnd ℂ) (algebraMap ℚ ℂ (x : ℚ)) = algebraMap ℚ ℂ x
    simp
  change sheafify.map m ≫ sheafify.map (conjConstantComplexPresheaf X) = sheafify.map m
  rw [← sheafify.map_comp, he]

theorem rational_conj_complex :
    fieldToComplexConstantSheafComplexInt ℚ X ≫ conjConstantComplexSheafComplexInt X =
    fieldToComplexConstantSheafComplexInt ℚ X := by
  rw [fieldToComplexConstantSheafComplexInt, conjConstantComplexSheafComplexInt,
    conjConstantComplexComplex, ← HomologicalComplex.extendMap_comp, ← Functor.map_comp,
    rational_conj_sheaf]

variable [IsIntegral X.left] [Smooth X.hom]
theorem rational_deRham_fixed (n : ℕ) (a : H^n(X; ℚ)) :
    deRhamConj X n (fieldToDeRhamCohomologyLinear ℚ X n a) =
      fieldToDeRhamCohomologyLinear ℚ X n a := by
  let u := (hypercohomologyAddEquivConstantCohomology ℚ X n).symm a
  have he : fieldToDeRhamCohomologyLinear ℚ X n a =
      complexConstantCohomologyDeRhamAddEquiv X n
        (hypercohomologyMap X (fieldToComplexConstantSheafComplexInt ℚ X) n u) := by
    rw [complexConstantCohomologyDeRhamAddEquiv_apply, ← hypercohomologyMap_comp_apply]
    rfl
  rw [he, deRhamConj_apply, AddEquiv.symm_apply_apply, ← hypercohomologyMap_comp_apply,
    rational_conj_complex]

theorem rational_hdg_iff_first (p : ℕ) (a : H^(2*p)(X; ℚ)) :
    a ∈ Hdg^p(X; ℚ) ↔ fieldToDeRhamCohomologyLinear ℚ X (2*p) a ∈
      hodgeFiltration X p ((2*p : ℕ) : ℤ) := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change deRhamConj X _ (fieldToDeRhamCohomologyLinear ℚ X (2*p) a) ∈
    hodgeFiltration X p ((2*p : ℕ) : ℤ)
  rwa [rational_deRham_fixed]

end OG10Bridge
