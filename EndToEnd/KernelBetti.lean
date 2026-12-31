import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.EvenAlgebra
import OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.Projection

/-! Canonical products and the maps on ordinary rational Betti cohomology. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction
open OAI.AlgebraicGeometry.Cycles.Functoriality


open CategoryTheory.Limits CartesianMonoidalCategory
open HodgeConjecture.Products.CM.SurfaceConstruction
abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety
abbrev Even (X : Variety) (p : ℕ) := (X.rationalCohomology (p + p) : Type)
abbrev RatCycle (X : Variety) (p : ℕ) := CycleClass.Geometric.DimensionCycles.RationalDimensionCycle X p

variable {X Y Z D : Variety}

def pullQ (f : X.toOver ⟶ Y.toOver) (p : ℕ) (u : Even Y p) : Even X p :=
  Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) (p + p) f u

def cupQ (X : Variety) (p q : ℕ) (a : Even X p) (b : Even X q) : Even X (p + q) :=
  cast (congrArg (fun n => (X.rationalCohomology n : Type)) (add_add_add_comm p p q q))
    (OAI.AlgebraicTopology.Products.CupCohomology.singularCohomologyCup (R := ℚ)
      (Betti.Scheme.schemePointSpace X.toOver) (p+p) (q+q) a b)

def pushQ (f : X.toOver ⟶ Y.toOver) (p q : ℕ)
    (h : p + Y.complexDimension = q + X.complexDimension) (u : Even X p) : Even Y q :=
  UnitCap.cohomologyPushforward f (HodgeConjecture.SurfaceConstructionQ.CM.map_isProper f) p q h u

/-- Order the factors as the second kernel followed by the first.
Every class here has even cohomological degree. -/
def convolution (f : D.toOver ⟶ X.toOver) (g : D.toOver ⟶ Y.toOver)
    (h : D.toOver ⟶ Z.toOver) (p q r : ℕ)
    (hd : q + p + Z.complexDimension = r + D.complexDimension)
    (a : Even X p) (b : Even Y q) : Even Z r :=
  pushQ h (q+p) r hd (cupQ D q p (pullQ g q b) (pullQ f p a))


abbrev pairV (A B : Variety) := Albanese.Construction.SegreClosed.tensorIntegralProjectiveVariety A B
abbrev leftV (A B : Variety) : (pairV A B).toOver ⟶ A.toOver := fst _ _
abbrev rightV (A B : Variety) : (pairV A B).toOver ⟶ B.toOver := snd _ _
abbrev tripleV (A B C : Variety) := pairV A (pairV B C)

def firstTwo (A B C : Variety) : (tripleV A B C).toOver ⟶ (pairV A B).toOver :=
  BinaryFan.IsLimit.lift (tensorProductIsBinaryProduct A.toOver B.toOver)
    (leftV A (pairV B C)) (rightV A (pairV B C) ≫ leftV B C)

def outerTwo (A B C : Variety) : (tripleV A B C).toOver ⟶ (pairV A C).toOver :=
  BinaryFan.IsLimit.lift (tensorProductIsBinaryProduct A.toOver C.toOver)
    (leftV A (pairV B C)) (rightV A (pairV B C) ≫ rightV B C)

variable (A B C : Variety)

theorem firstTwo_left : firstTwo A B C ≫ leftV A B = leftV A (pairV B C) :=
  BinaryFan.IsLimit.lift_fst (tensorProductIsBinaryProduct _ _) _ _

theorem firstTwo_right :
    firstTwo A B C ≫ rightV A B = rightV A (pairV B C) ≫ leftV B C :=
  BinaryFan.IsLimit.lift_snd (tensorProductIsBinaryProduct _ _) _ _

theorem outerTwo_left : outerTwo A B C ≫ leftV A C = leftV A (pairV B C) :=
  BinaryFan.IsLimit.lift_fst (tensorProductIsBinaryProduct _ _) _ _

theorem outerTwo_right :
    outerTwo A B C ≫ rightV A C = rightV A (pairV B C) ≫ rightV B C :=
  BinaryFan.IsLimit.lift_snd (tensorProductIsBinaryProduct _ _) _ _

theorem dim_pair : (pairV A B).complexDimension = A.complexDimension + B.complexDimension :=
  product_complexDimension _ _

/-- A degree-zero correspondence from A to B has codimension dim A. -/
abbrev KernelClass (A B : Variety) := Even (pairV A B) A.complexDimension
abbrev KernelCycle (A B : Variety) := RatCycle (pairV A B) A.complexDimension
def kernelClass (z : KernelCycle A B) : KernelClass A B :=
  (pairV A B).geometricCycleClassMap _ z

/-- Action on H², directly by the two projections and the cup product. -/
def actH2 (a : KernelClass A B) (u : Even A 1) : Even B 1 :=
  pushQ (rightV A B) (A.complexDimension+1) 1 (by rw [dim_pair]; omega)
    (cupQ _ A.complexDimension 1 a (pullQ (leftV A B) 1 u))

theorem conv_degree :
    B.complexDimension + A.complexDimension + (pairV A C).complexDimension =
      A.complexDimension + (tripleV A B C).complexDimension := by
  unfold tripleV
  rw [dim_pair, dim_pair, dim_pair]
  omega

def compositeClass (a : KernelClass A B) (b : KernelClass B C) : KernelClass A C :=
  convolution (firstTwo A B C) (rightV A (pairV B C)) (outerTwo A B C)
    A.complexDimension B.complexDimension A.complexDimension (conv_degree A B C) a b

end OG10Bridge
