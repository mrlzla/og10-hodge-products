import KernelBetti

/-! Gysin calculus in even degree. The adjunction uses the native
Poincaré map, with the front-cap sign removed by even parity. -/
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

theorem cupQ_even (X : Variety) (p q : ℕ) (u : Even X p) (v : Even X q) :
    cupQ X p q u v = ComplexOperations.CM.Construction.evenCup ℚ
      (Betti.Scheme.schemePointSpace X.toOver) p q u v :=
  (ComplexOperations.CM.Construction.cohomologyCast_eq_cast (R := ℚ)
    (Betti.Scheme.schemePointSpace X.toOver) (add_add_add_comm p p q q)
    (cup (Betti.Scheme.schemePointSpace X.toOver) (p+p) (q+q) u v)).symm

theorem cupQ_swap (X : Variety) (p q : ℕ) (u : Even X p) (v : Even X q) :
    HEq (cupQ X p q u v) (cupQ X q p v u) := by
  rw [cupQ_even, cupQ_even]
  exact EvenAlgebra.CM.Construction.evenCup_comm_heq _ _ _ _ _

theorem cupQ_assoc_one (X : Variety) (p q : ℕ) (u : Even X p) (v : Even X q) (w : Even X 1) :
    cupQ X (p+q) 1 (cupQ X p q u v) w = cupQ X p (q+1) u (cupQ X q 1 v w) := by
  simp only [cupQ_even]
  exact eq_of_heq (EvenAlgebra.CM.Construction.evenCup_assoc_heq (R := ℚ)
    (Betti.Scheme.schemePointSpace X.toOver) p q 1 u v w)

theorem pullQ_cup (f : X.toOver ⟶ Y.toOver) (p q : ℕ) (u : Even Y p) (v : Even Y q) :
    pullQ f (p+q) (cupQ Y p q u v) = cupQ X p q (pullQ f p u) (pullQ f q v) := by
  unfold pullQ cupQ
  rw [scheme_pullback_cast f (add_add_add_comm p p q q), scheme_cup_pullback]

theorem pullQ_comp (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p : ℕ) (u : Even Z p) : pullQ f p (pullQ g p u) = pullQ (X := X) (Y := Z) (f ≫ g) p u :=
  scheme_pullback_comp f g _ _

/-- Pair an even class with an arbitrary complementary-degree test class. -/
def testQ (X : Variety) (n p : ℕ) (hd : n + (p+p) = 2*X.complexDimension)
    (c : X.rationalCohomology n) (u : Even X p) : ℚ :=
  pairing (nativePoincareData X) hd c u

theorem pushQ_test (f : X.toOver ⟶ Y.toOver) (p q n : ℕ)
    (hd : p + Y.complexDimension = q + X.complexDimension)
    (hy : n + (q+q) = 2*Y.complexDimension)
    (c : Y.rationalCohomology n) (a : Even X p) :
    testQ Y n q hy c (pushQ f p q hd a) =
      testQ X n p (by omega) (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) n f c) a := by
  have h := pairing_pushforward (nativePoincareData X) (nativePoincareData Y)
    (schemeComplexPointsFunctor.map f) (a := p+p) (b := q+q) (r := n)
    (by omega) (by omega) (by omega) hy c a
  erw [nativePushforward_eq_Functoriality f p q n hd] at h
  exact h

theorem pushQ_comp (f : X.toOver ⟶ Y.toOver) (g : Y.toOver ⟶ Z.toOver)
    (p q r : ℕ) (hf : p + Y.complexDimension = q + X.complexDimension)
    (hg : q + Z.complexDimension = r + Y.complexDimension) (hr : r ≤ Z.complexDimension)
    (a : Even X p) :
    pushQ g q r hg (pushQ f p q hf a) =
      pushQ (X := X) (Y := Z) (f ≫ g) p r (by omega) a := by
  let n := 2*(Z.complexDimension-r)
  have hn : n+(r+r) = 2*Z.complexDimension := by unfold n; omega
  apply pairing_ext_right (nativePoincareData Z) hn
  intro c
  change testQ Z n r hn c _ = testQ Z n r hn c _
  rw [pushQ_test, pushQ_test, pushQ_test, scheme_pullback_comp]

/-- Pulling a factor out of the proper pushforward. -/
theorem pushQ_projection (f : X.toOver ⟶ Y.toOver) (p q s : ℕ)
    (hd : q + Y.complexDimension = s + X.complexDimension)
    (hs : p+s ≤ Y.complexDimension) (u : Even Y p) (v : Even X q) :
    pushQ f (p+q) (p+s) (by omega) (cupQ X p q (pullQ f p u) v) =
      cupQ Y p s u (pushQ f q s hd v) := by
  let : CompactSpace (Betti.Scheme.schemePointSpace X.toOver) := inferInstanceAs (CompactSpace X.analyticSpace)
  let : CompactSpace (Betti.Scheme.schemePointSpace Y.toOver) := inferInstanceAs (CompactSpace Y.analyticSpace)
  let : T2Space (Betti.Scheme.schemePointSpace X.toOver) := inferInstanceAs (T2Space X.analyticSpace)
  let : T2Space (Betti.Scheme.schemePointSpace Y.toOver) := inferInstanceAs (T2Space Y.analyticSpace)
  let t := 2 * (Y.complexDimension - (p+s))
  have h := IntersectionTheory.ProjectionFormula.Chow.Construction.projection_formula
    (nativePoincareData X) (nativePoincareData Y) (schemeComplexPointsFunctor.map f)
    (p+p) (q+q) (s+s) (2 * (Y.complexDimension - s)) t
    (by omega) (by omega) (by unfold t; omega) (by unfold t; omega) u v
  rw [← Projection.CM.Construction.native_pushforward_cast f _ ((p+q)+(p+q)) _ _
    (add_add_add_comm p p q q) _ (by unfold t; omega)] at h
  have ht : (p+s)+(p+s)+t = 2*Y.complexDimension := by unfold t; omega
  have hh : (p+q)+(p+q)+t = 2*X.complexDimension := by omega
  have transY : ∀ (i j : ℕ) (e : i = j) (hi : i+t = 2*Y.complexDimension)
      (hj : j+t = 2*Y.complexDimension) (x : X.rationalCohomology ((p+q)+(p+q))),
      cast (congrArg (fun n => (Y.rationalCohomology n : Type)) e)
        (IntersectionTheory.ProjectionFormula.Definitions.pushforward (nativePoincareData X)
          (nativePoincareData Y) (schemeComplexPointsFunctor.map f) _ i t hh hi x) =
        IntersectionTheory.ProjectionFormula.Definitions.pushforward (nativePoincareData X)
          (nativePoincareData Y) (schemeComplexPointsFunctor.map f) _ j t hh hj x := by
    intro i j e hi hj x
    subst j
    rfl
  have h' := congrArg (cast (congrArg (fun n => (Y.rationalCohomology n : Type))
    (add_add_add_comm p p s s))) h
  rw [transY _ _ (add_add_add_comm p p s s) _ ht] at h'
  erw [nativePushforward_eq_Functoriality f (p+q) (p+s) _ (by omega),
    nativePushforward_eq_Functoriality f q s _ hd] at h'
  exact h'

theorem pushQ_congr (f : X.toOver ⟶ Y.toOver) (p p' q q' : ℕ)
    (h : p+Y.complexDimension = q+X.complexDimension)
    (h' : p'+Y.complexDimension = q'+X.complexDimension)
    (hp : p = p') (hq : q = q') (x : Even X p) (x' : Even X p') (hx : HEq x x') :
    HEq (pushQ f p q h x) (pushQ f p' q' h' x') := by
  subst p'
  subst q'
  cases hx
  rfl

theorem pushQ_right (f : X.toOver ⟶ Y.toOver) (p q s : ℕ)
    (hd : q + Y.complexDimension = s + X.complexDimension)
    (hs : s+p ≤ Y.complexDimension) (u : Even Y p) (v : Even X q) :
    pushQ f (q+p) (s+p) (by omega) (cupQ X q p v (pullQ f p u)) =
      cupQ Y s p (pushQ f q s hd v) u := by
  apply eq_of_heq
  exact (pushQ_congr f (q+p) (p+q) (s+p) (p+s) (by omega) (by omega)
    (Nat.add_comm _ _) (Nat.add_comm _ _) _ _ (cupQ_swap X q p v (pullQ f p u))).trans
      ((heq_of_eq (pushQ_projection f p q s hd (by omega) u v)).trans (cupQ_swap Y p s u _))

end OG10Bridge
