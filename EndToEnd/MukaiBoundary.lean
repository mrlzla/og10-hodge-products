import OrbitTrace

/-! The leading term may include external corrections, and the
comparison on a resolution may differ by boundary divisors. -/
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


variable (S : Variety)

/-- The three kinds of external degree-four terms. The mixed term only
requires a divisor on the first factor. -/
def ExternalTerms : Submodule ℚ (Even (pairV S S) 2) :=
  Submodule.span ℚ { a |
    (∃ d, a = pullQ (leftV S S) 2 d) ∨
    (∃ e, a = pullQ (rightV S S) 2 e) ∨
    (∃ (d e : Even S 1), d ∈ S.geometricAlgebraicClasses 1 ∧
      a = cupQ _ 1 1 (pullQ (rightV S S) 1 e) (pullQ (leftV S S) 1 d)) }

theorem external_vanish [PathConnectedSpace S.analyticSpace]
    (hs : S.complexDimension = 2) (u : Even S 1) (hu : KilledByCurves S u) :
    ExternalTerms S ≤ LinearMap.ker (actionFour S hs u) := by
  apply Submodule.span_le.mpr
  intro a ha
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  rcases ha with ⟨d,rfl⟩ | ⟨e,rfl⟩ | ⟨d,e,hd,rfl⟩
  · exact pure_left_zero S hs d u
  · exact pure_right_zero S hs e u
  · exact mixed_zero S hs d e u hd hu

/-- An external support times a degree-two class from the base. This
includes the extra product caused by tensoring on the parameter. -/
theorem twist_external (D E H : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1) :
    cupQ _ 1 1 (pullQ (rightV S S) 1 H)
      (pullQ (leftV S S) 1 D + pullQ (rightV S S) 1 E) ∈ ExternalTerms S := by
  have he (v w z : Even (pairV S S) 1) :
      cupQ _ 1 1 v (w+z) = cupQ _ 1 1 v w + cupQ _ 1 1 v z := by
    simp only [cupQ_even, map_add]
  rw [he, ← pullQ_cup]
  apply Submodule.add_mem
  · exact Submodule.subset_span (Or.inr (Or.inr ⟨D,H,hd,rfl⟩))
  · exact Submodule.subset_span (Or.inr (Or.inl ⟨_,rfl⟩))

theorem mukai_mod_external [PathConnectedSpace S.analyticSpace]
    (hs : S.complexDimension = 2) (s : S.toOver ⟶ S.toOver)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (e : S.toOver ⟶ Z.toOver) (p : Z.toOver ⟶ S.toOver)
    (D E u : Even S 1) (hd : D ∈ S.geometricAlgebraicClasses 1)
    (hu : KilledByCurves S u) (fixed : pullQ s 1 u = u)
    (ρ : ℚ) (ne : ρ ≠ 0) (ch : Even (pairV S S) 2)
    (hch : ch - ρ • orbitFour S hs s (e ≫ p) D E ∈ ExternalTerms S) :
    actionFour S hs u (ρ⁻¹ • ch) = (3:ℚ) • u := by
  have h := LinearMap.mem_ker.mp (external_vanish S hs u hu hch)
  rw [map_sub, sub_eq_zero] at h
  rw [map_smul, h, map_smul, inv_smul_smul₀ ne, orbitFour_action S hs s Z hz e p D E u hd hu fixed]

theorem pull_annihilator {V R : Variety} (j : R.toOver ⟶ V.toOver)
    (hv : 1 ≤ V.complexDimension) (hr : 1 ≤ R.complexDimension)
    (x : Even V 1) (h : KilledByCurves V x) : KilledByCurves R (pullQ j 1 x) := by
  rw [← transpose_graph_action j hr]
  exact kernel_preserves_curve_annihilator hv _ ⟨resolvedKernel j (𝟙 R.toOver) rfl,rfl⟩ _ h

theorem scalar_annihilator {V : Variety} (r : ℚ) (x : Even V 1) (h : KilledByCurves V x) :
    KilledByCurves V (r • x) := by
  intro m hm b hb
  have he := h m hm b hb
  unfold testQ IntersectionTheory.ProjectionFormula.Cohomology.Construction.pairing at he ⊢
  rw [map_smul, map_smul, he, smul_zero]

end OG10Bridge
