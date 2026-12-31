import OrbitChern
import MukaiBoundary

/-! The two libraries' projectivity predicates on exactly the same scheme. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000


def finiteModel (V : Variety) : SchFT ℂ where
  X := V.carrier
  π := V.structureMap
  sft := by
    let : IsProper V.structureMap := V.presentation.isProper
    constructor

theorem standardProjective (n : ℕ) :
    IsProjective (OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase n) := by
  rw [← ProjectivePresentationComparison.ProjectiveCharts.projectiveSpaceToBase_complex_eq]
  apply IsProjective.of_isPullback
    (ProjectiveBaseChange.ProjectiveCharts.projectiveCoefficientMap_isPullback ℤ ℂ n)
  let f := ProjectiveChartSchemes.ProjectiveCharts.projectiveSpaceToBase ℤ n
  let g : ProjectiveChartSchemes.ProjectiveCharts.projectiveSpace ℤ n ⟶
      PSpace (Fin (n+1)) := 𝟙 _
  have hg : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (𝟙 _))
  have hi : IsClosedImmersion (prod.lift f g ≫ prod.snd) := by rw [prod.lift_snd]; exact hg
  let : IsSeparated (prod.snd : Spec (.of ℤ) ⨯ PSpace (Fin (n+1)) ⟶ _) :=
    MorphismProperty.of_isPullback (P := @IsSeparated)
      (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  exact ⟨⟨Fin (n+1),inferInstance,g,IsClosedImmersion.of_comp _ prod.snd⟩⟩

theorem finiteModel_sp (V : Variety) : SP (finiteModel V) := by
  refine ⟨V.presentation.smooth, ?_⟩
  let p := V.presentation.projective
  change IsProjective V.structureMap
  have he : p.embedding ≫
      OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase
        p.ambientDimension = V.structureMap := p.over_base
  rw [← he]
  let : IsClosedImmersion p.embedding := p.closedImmersion
  let := standardProjective p.ambientDimension
  exact IsProjective.comp_isClosedImmersion _ _

theorem native_KRegular (V : Variety) : KRegular (finiteModel V).X :=
  orbit_regular (finiteModel_sp V)

end OG10Bridge
