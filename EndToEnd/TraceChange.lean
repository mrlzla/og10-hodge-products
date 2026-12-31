import Gysin

/-! Base change for integration along A in the degree landing in H².
We compare the two top traces up to one nonzero rational scalar independent
of both the kernel and the test vector. This is enough for rational cycles. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Poincare.CM.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.CupPullback.CM.Construction

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Variety}

open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.TopTrace.CM.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Projection.CM.Construction
open OAI.AlgebraicTopology.Kunneth.Add.Construction
open CategoryTheory.Limits CartesianMonoidalCategory
open scoped TensorProduct

variable (A B : Variety)

def integrateA : Even (pairV A B) (A.complexDimension+1) →ₗ[ℚ] Even B 1 :=
  Cycles.Functoriality.UnitCap.cohomologyPushforward (rightV A B)
    (HodgeConjecture.SurfaceConstructionQ.CM.map_isProper (rightV A B))
    (A.complexDimension+1) 1 (by rw [dim_pair]; omega)

/-- A test class on B pairs trivially with these terms by dimension. -/
theorem integrate_low (hb : 1 ≤ B.complexDimension)
    (i j : ℕ) (hij : i+j = (A.complexDimension+1)+(A.complexDimension+1))
    (hi : 2 < i) (b : B.rationalCohomology i) (a : A.rationalCohomology j) :
    integrateA A B
      (cast (congrArg (fun n => ((pairV A B).rationalCohomology n : Type)) hij)
        (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
          (Z := (pairV A B).presentation) (rightV A B) (leftV A B) i j b a)) = 0 := by
  let n := 2*(B.complexDimension-1)
  have hn : n+(1+1) = 2*B.complexDimension := by unfold n; omega
  apply pairing_ext_right (nativePoincareData B) hn
  intro c
  change testQ B n 1 hn c (pushQ (rightV A B) (A.complexDimension+1) 1
    (by rw [dim_pair]; omega) _) = testQ B n 1 hn c 0
  rw [pushQ_test]
  have hzero : cup (Betti.Scheme.schemePointSpace B.toOver) n i c b = 0 :=
    B.rationalCohomology_eq_zero_of_dimension_lt _ (by omega) _
  have aux : ∀ (k : ℕ) (e : i+j = k) (h : n+k = 2*(pairV A B).complexDimension),
      pairing (nativePoincareData (pairV A B)) h
        (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) n (rightV A B) c)
        (cast (congrArg (fun d => ((pairV A B).rationalCohomology d : Type)) e)
          (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
            (Z := (pairV A B).presentation) (rightV A B) (leftV A B) i j b a)) = 0 := by
    intro k e h
    subst k
    simp only [cast_eq]
    unfold exteriorProduct
    rw [← pairing_assoc (p := n) (q := i) (r := j) (nativePoincareData (pairV A B)) (by omega), ← scheme_cup_pullback, hzero]
    simp [pairing]
  exact (aux _ hij (by rw [dim_pair]; omega)).trans (by simp [testQ, pairing])

/-- Test the top summand using the trace A × B → B of a generator. -/
theorem integrate_top (hb : 1 ≤ B.complexDimension) (b : Even B 1)
    (a : Even A A.complexDimension) (r : ℚ)
    (hr : r • Cycles.Functoriality.UnitCap.cohomologyUnit B = factorTraceMap A B a)
    (h : 2 + (A.complexDimension+A.complexDimension) =
      (A.complexDimension+1)+(A.complexDimension+1)) :
    integrateA A B
      (cast (congrArg (fun n => ((pairV A B).rationalCohomology n : Type)) h)
        (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
          (Z := (pairV A B).presentation) (rightV A B) (leftV A B) 2 _ b a)) = r • b := by
  have hh := native_projection_top (rightV A B) A.complexDimension 1
    (by rw [dim_pair, Nat.add_comm]) hb b (pullQ (leftV A B) A.complexDimension a)
  have hc : ∀ (k : ℕ) (e : 1+A.complexDimension = k)
      (e' : 2 + (A.complexDimension+A.complexDimension) = k+k),
      pushQ (rightV A B) k 1 (by rw [dim_pair]; omega)
        (cast (congrArg (fun n => ((pairV A B).rationalCohomology n : Type)) e')
          (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
            (Z := (pairV A B).presentation) (rightV A B) (leftV A B) 2 _ b a)) =
        cup (Betti.Scheme.schemePointSpace B.toOver) 2 0 b (factorTraceMap A B a) := by
    intro k e _
    subst k
    exact hh
  have hu : cup (Betti.Scheme.schemePointSpace B.toOver) 2 0 b
      (Cycles.Functoriality.UnitCap.cohomologyUnit B) = b := by
    exact eq_of_heq ((EvenAlgebra.CM.Construction.evenCup_heq_cup (R := ℚ)
      (Betti.Scheme.schemePointSpace B.toOver) 1 0 b
      (Cycles.Functoriality.UnitCap.cohomologyUnit B)).symm.trans
      (EvenAlgebra.CM.Construction.evenCup_one_right_heq (R := ℚ)
        (Betti.Scheme.schemePointSpace B.toOver) 1 b))
  exact (hc _ (Nat.add_comm _ _) h).trans (by rw [← hr, map_smul, hu])

/-- Künneth induction using the genuine rational equivalence on A × B. -/
theorem ext_products (n : ℕ) {W : Type} [AddCommGroup W] [Module ℚ W]
    (l r : (pairV A B).rationalCohomology n →ₗ[ℚ] W)
    (h : ∀ (i j : ℕ) (e : i+j = n) (b : B.rationalCohomology i)
      (a : A.rationalCohomology j),
      let u := cast (congrArg (fun k => ((pairV A B).rationalCohomology k : Type)) e)
        (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
          (Z := (pairV A B).presentation) (rightV A B) (leftV A B) i j b a)
      l u = r u) : l = r := by
  let k := kunnethMap (X := B.presentation) (Y := A.presentation) (Z := (pairV A B).presentation)
    (rightV A B) (leftV A B) n
  have hs : Function.Surjective k := (kunnethMap_bijective (X := B.presentation)
    (Y := A.presentation) (Z := (pairV A B).presentation) (rightV A B) (leftV A B)
    (BinaryFan.isLimitFlip (tensorProductIsBinaryProduct _ _)) n).2
  suffices hh : l.comp k = r.comp k by
    ext x
    obtain ⟨y, rfl⟩ := hs x
    exact LinearMap.congr_fun hh y
  apply DirectSum.linearMap_ext
  intro ij
  apply TensorProduct.ext'
  intro b a
  change l (k (DirectSum.lof ℚ (DegreePairs n)
      (fun d => KunnethSummand B.presentation A.presentation d.val) ij (b ⊗ₜ[ℚ] a))) =
    r (k (DirectSum.lof ℚ (DegreePairs n)
      (fun d => KunnethSummand B.presentation A.presentation d.val) ij (b ⊗ₜ[ℚ] a)))
  unfold k
  rw [kunnethMap_lof_tmul]
  exact h _ _ ij.property b a

variable (C : Variety)

theorem trace_ratio [PathConnectedSpace A.analyticSpace] [PathConnectedSpace B.analyticSpace]
    [PathConnectedSpace C.analyticSpace] :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ a : Even A A.complexDimension, ∃ t : ℚ,
      t • Cycles.Functoriality.UnitCap.cohomologyUnit B = factorTraceMap A B a ∧
      (k*t) • Cycles.Functoriality.UnitCap.cohomologyUnit C = factorTraceMap A C a := by
  have hr : Module.finrank ℚ (Even A A.complexDimension) = 1 := by
    have h := rationalTop_finrank A
    rw [two_mul] at h
    exact h
  obtain ⟨a, ha, hall⟩ := finrank_eq_one_iff'.mp hr
  obtain ⟨b, hb⟩ := rationalH0_smul_unit B (factorTraceMap A B a)
  obtain ⟨c, hc⟩ := rationalH0_smul_unit C (factorTraceMap A C a)
  have nb : b ≠ 0 := by
    intro e
    exact factorTraceMap_ne_zero A B a ha (by rw [← hb, e, zero_smul])
  have nc : c ≠ 0 := by
    intro e
    exact factorTraceMap_ne_zero A C a ha (by rw [← hc, e, zero_smul])
  refine ⟨c/b, div_ne_zero nc nb, ?_⟩
  intro u
  obtain ⟨r, rfl⟩ := hall u
  refine ⟨r*b, ?_, ?_⟩
  · rw [mul_smul, hb, map_smul]
  · rw [show c / b * (r*b) = r*c by field_simp, mul_smul, hc, map_smul]

/-- Pullback along a product square commutes with integration up to one
fixed nonzero rational factor. No convention on product orientations. -/
theorem integration_change [PathConnectedSpace A.analyticSpace] [PathConnectedSpace B.analyticSpace]
    [PathConnectedSpace C.analyticSpace]
    (hb : 1 ≤ B.complexDimension) (hc : 1 ≤ C.complexDimension)
    (f : C.toOver ⟶ B.toOver) (g : (pairV A C).toOver ⟶ (pairV A B).toOver)
    (hl : g ≫ leftV A B = leftV A C) (hr : g ≫ rightV A B = rightV A C ≫ f) :
    ∃ k : ℚ, k ≠ 0 ∧ ∀ z : Even (pairV A B) (A.complexDimension+1),
      integrateA A C (pullQ g (A.complexDimension+1) z) =
        k • pullQ f 1 (integrateA A B z) := by
  obtain ⟨k, nk, ht⟩ := trace_ratio A B C
  refine ⟨k, nk, ?_⟩
  let d := A.complexDimension
  let n := (d+1)+(d+1)
  let l := (integrateA A C).comp (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) n g).hom
  let r := k • ((Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 2 f).hom.comp (integrateA A B))
  suffices hh : l = r from fun z => LinearMap.congr_fun hh z
  apply ext_products A B n l r
  intro i j e b a
  dsimp only [l, r, LinearMap.comp_apply, LinearMap.smul_apply]
  have hg : ∀ (m : ℕ) (h : i+j = m),
      Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) m g
        (cast (congrArg (fun t => ((pairV A B).rationalCohomology t : Type)) h)
          (exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
            (Z := (pairV A B).presentation) (rightV A B) (leftV A B) i j b a)) =
        cast (congrArg (fun t => ((pairV A C).rationalCohomology t : Type)) h)
          (exteriorProduct (R := ℚ) (X := C.presentation) (Y := A.presentation)
            (Z := (pairV A C).presentation) (rightV A C) (leftV A C) i j
            (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) i f b) a) := by
    intro m h
    subst m
    simp only [cast_eq]
    unfold exteriorProduct
    rw [scheme_cup_pullback, scheme_pullback_comp, scheme_pullback_comp g, hl, hr,
      scheme_pullback_comp]
  by_cases hj : A.complexDimension+A.complexDimension < j
  · have az := A.rationalCohomology_eq_zero_of_dimension_lt j (by omega) a
    have hz : exteriorProduct (R := ℚ) (X := B.presentation) (Y := A.presentation)
        (Z := (pairV A B).presentation) (rightV A B) (leftV A B) i j b a = 0 := by
      simp [exteriorProduct, az]
    have cz : ∀ (m : ℕ) (h : i+j = m),
        cast (congrArg (fun t => ((pairV A B).rationalCohomology t : Type)) h)
          (0 : (pairV A B).rationalCohomology (i+j)) = 0 := by
      intro m h
      subst m
      rfl
    rw [hz, cz n e, map_zero, map_zero, map_zero, map_zero, smul_zero]
  change integrateA A C (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) n g _) =
    k • Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 2 f (integrateA A B _)
  rw [hg n e]
  unfold n d at e
  by_cases hi : 2 < i
  · rw [integrate_low A C hc _ _ e hi, integrate_low A B hb _ _ e hi, map_zero, smul_zero]
  have ei : i = 2 := by omega
  have ej : j = A.complexDimension+A.complexDimension := by omega
  subst i
  subst j
  obtain ⟨t, hB, hC⟩ := ht a
  rw [integrate_top A C hc _ a _ hC e, integrate_top A B hb b a _ hB e, map_smul, mul_smul]

end OG10Bridge
