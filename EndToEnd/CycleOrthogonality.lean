import Composition

/-! Algebraic kernels preserve the annihilator of complementary cycles.
This only uses Poincaré adjunction and closure of the algebraic image. -/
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

open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Poincare.CM.Construction
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction

variable {X Y : Variety}

def KilledByCurves (X : Variety) (x : Even X 1) : Prop :=
  ∀ (m : ℕ) (h : m+1 = X.complexDimension) (b : Even X m),
    b ∈ X.geometricAlgebraicClasses m → testQ X (m+m) 1 (by omega) b x = 0

def SeparatesDivisors (X : Variety) : Prop :=
  ∀ x : Even X 1, x ∈ X.geometricAlgebraicClasses 1 → KilledByCurves X x → x = 0

theorem testQ_swap (X : Variety) (n m : ℕ)
    (h : n+n+(m+m) = 2*X.complexDimension) (x : Even X n) (y : Even X m) :
    testQ X (n+n) m h x y = testQ X (m+m) n (by omega) y x := by
  unfold testQ
  rw [pairing_comm _ h (by omega)]
  have he : (-1 : ℚ)^((n+n)*(m+m)) = 1 := by rw [add_mul, pow_add, ← mul_pow]; simp
  rw [he, one_mul]

theorem testQ_cup (X : Variety) (a b c : ℕ)
    (h : a+b+c = X.complexDimension) (x : Even X a) (y : Even X b) (z : Even X c) :
    testQ X (a+a) (b+c) (by omega) x (cupQ X b c y z) =
    testQ X ((a+b)+(a+b)) c (by omega) (cupQ X a b x y) z := by
  have left : ∀ (d : ℕ) (e : (b+b)+(c+c) = d)
      (hd : a+a+d = 2*X.complexDimension),
      pairing (nativePoincareData X) hd x
        (cast (congrArg (fun k => (X.rationalCohomology k : Type)) e)
          (cup (Betti.Scheme.schemePointSpace X.toOver) (b+b) (c+c) y z)) =
      pairing (nativePoincareData X) (by omega) x
        (cup (Betti.Scheme.schemePointSpace X.toOver) (b+b) (c+c) y z) := by
    intro d e hd
    subst d
    rfl
  have right : ∀ (d : ℕ) (e : (a+a)+(b+b) = d)
      (hd : d+(c+c) = 2*X.complexDimension),
      pairing (nativePoincareData X) hd
        (cast (congrArg (fun k => (X.rationalCohomology k : Type)) e)
          (cup (Betti.Scheme.schemePointSpace X.toOver) (a+a) (b+b) x y)) z =
      pairing (nativePoincareData X) (by omega)
        (cup (Betti.Scheme.schemePointSpace X.toOver) (a+a) (b+b) x y) z := by
    intro d e hd
    subst d
    rfl
  exact (left _ (add_add_add_comm b b c c) (by omega)).trans
    ((pairing_assoc (nativePoincareData X) (p := a+a) (q := b+b) (r := c+c)
      (by omega) (by omega) x y z).symm.trans (right _ (add_add_add_comm a a b b) (by omega)).symm)

/-- A dual test curve on Y pulls back through the transposed kernel to
an algebraic curve class on X. -/
theorem kernel_preserves_curve_annihilator (hx : 1 ≤ X.complexDimension)
    (a : KernelClass X Y) (ha : a ∈ (pairV X Y).geometricAlgebraicClasses X.complexDimension)
    (x : Even X 1) (ht : KilledByCurves X x) :
    KilledByCurves Y (actH2 X Y a x) := by
  intro m hm b hb
  let k := X.complexDimension-1
  have hk : k+1 = X.complexDimension := by unfold k; omega
  let u := cupQ (pairV X Y) m X.complexDimension (pullQ (rightV X Y) m b) a
  have hu : u ∈ (pairV X Y).geometricAlgebraicClasses (m+X.complexDimension) :=
    cupQ_algebraic _ _ _ _ (pullQ_algebraic (rightV X Y) m b hb) ha
  have hd : m+X.complexDimension + X.complexDimension = k+(pairV X Y).complexDimension := by
    rw [dim_pair]
    omega
  have hcurve := CycleOperations.CM.Construction.rational_pushforward_algebraic
    DimensionPreserving.Construction.cycleClass_proper_pushforward
    (leftV X Y) (map_isProper (leftV X Y)) _ k hd u hu
  have he := ht k hk (pushQ (leftV X Y) _ k hd u) hcurve
  rw [testQ_swap X k 1, pushQ_test, testQ_swap _ 1 (m+X.complexDimension)] at he
  unfold actH2
  rw [pushQ_test]
  exact (testQ_cup (pairV X Y) m X.complexDimension 1 (by rw [dim_pair]; omega)
    (pullQ (rightV X Y) m b) a (pullQ (leftV X Y) 1 x)).trans he

theorem curve_annihilator_sub {x y : Even X 1} (hx : KilledByCurves X x)
    (hy : KilledByCurves X y) : KilledByCurves X (x-y) := by
  intro m h b hb
  have he := hx m h b hb
  have hf := hy m h b hb
  unfold testQ pairing at he hf ⊢
  rw [map_sub, map_sub, he, hf, sub_zero]

end OG10Bridge
