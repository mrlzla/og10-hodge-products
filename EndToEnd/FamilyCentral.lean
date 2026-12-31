import MukaiSheaf
import OrbitFibers
import OrbitOverlap
import OrbitSixSteps

/-! Replace the free choice of a degree-four class in the central
certificate by the Chern character of the tested sheaf. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open OAI.AlgebraicGeometry.ComplexMultiplication
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ}
variable {A F : Marked V 2} {R : Variety} {P : PeriodFrame V n}
variable {s : (space A).toOver ⟶ (space A).toOver}
  {π : R.toOver ⟶ (space A).toOver} {q : R.toOver ⟶ (space F).toOver}

theorem family_period_match (H : OrbitReadout A F R P s π q)
    (ha : CurveMark A) (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (G : OrbitFamily (space A) s (e ≫ p)) (T : ProductTransport (space A))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ G.chain) (x : V) :
    pullQ q 1 (F.vector x) =
      pullQ π 1 (actionFour (space A) A.dim (A.vector x)
        ((G.ρ : ℚ)⁻¹ • sheafCharacter (space A) T.prod G.fp)) := by
  rw [chart_pull_three H, @family_mukai_three (space A) s A.connected A.dim Z hz e p
    G T pb low _ ((ha _).mpr ⟨x,rfl⟩) (chart_invariant H x)]

def centralFromFamily (H : OrbitReadout A F R P s π q)
    (ha : CurveMark A) (hf : CurveMark F) (hr : R.complexDimension = 2)
    (sep : SeparatesDivisors R)
    (degπ : DegreeOnUnit π (hr.trans A.dim.symm) 1)
    (degq : DegreeOnUnit q (hr.trans F.dim.symm) 3)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (G : OrbitFamily (space A) s (e ≫ p)) (T : ProductTransport (space A))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ G.chain)
    (x : V) (hx : squareTwo (space A) A.dim (A.vector x) ≠ 0) : CentralThree where
  S := space A
  F := space F
  R := R
  hs := A.dim
  hf := F.dim
  hr := hr
  connected := A.connected
  σ := s
  π := π
  q := q
  birational_degree := degπ
  quotient_degree := degq
  point := Z
  hpoint := hz
  e := e
  P := p
  D := nativeFirst (space A) T.src G.D
  E := nativeFirst (space A) T.src G.E
  divisor := T.algebraic G.D
  x := A.vector x
  trans := (ha _).mpr ⟨x,rfl⟩
  invariant := chart_invariant H x
  nonisotropic := hx
  ρ := G.ρ
  nonzero := by exact_mod_cast G.nonzero
  ch := sheafCharacter (space A) T.prod G.fp
  leading := @family_leading (space A) s (e ≫ p) A.connected A.dim G T pb low
  y := F.vector x
  fixedTrans := (hf _).mpr ⟨x,rfl⟩
  separates := sep
  comparison := by
    rw [family_period_match H ha Z hz e p G T pb low x, sub_self]
    exact Submodule.zero_mem _

theorem central_certificate_of_family [Nontrivial V] (H : OrbitReadout A F R P s π q)
    (ha : CurveMark A) (hf : CurveMark F) (norm : CupNormalized A)
    (hr : R.complexDimension = 2) (sep : SeparatesDivisors R)
    (degπ : DegreeOnUnit π (hr.trans A.dim.symm) 1)
    (degq : DegreeOnUnit q (hr.trans F.dim.symm) 3)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (G : OrbitFamily (space A) s (e ≫ p)) (T : ProductTransport (space A))
    (pb : bettiQ.BundleFormula firstQ SP) (low : SectionLow bettiQ firstQ G.chain) :
    ∃ (C : CentralThree) (x : V), squareTwo C.S C.hs C.x =
      squareTwo (space A) A.dim (A.vector x) ∧ squareTwo C.F C.hf C.y =
        3 * squareTwo (space A) A.dim (A.vector x) := by
  obtain ⟨x,hx⟩ := nonisotropic_marked A norm
  let C := centralFromFamily H ha hf hr sep degπ degq Z hz e p G T pb low x hx
  exact ⟨C,x,rfl,central_square_three C⟩

end OG10Bridge
