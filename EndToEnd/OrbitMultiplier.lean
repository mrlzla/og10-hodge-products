import MukaiBoundary

/-! Isolate the specialization calculation at order three. The two
surface degrees refer to the pushforward of the unit class. -/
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


open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Cohomology.Construction

def squareTwo (S : Variety) (hs : S.complexDimension = 2) (u : Even S 1) : ℚ :=
  testQ S 2 1 (by omega) u u

theorem square_pull {R F : Variety} (hr : R.complexDimension = 2)
    (hf : F.complexDimension = 2) (q : R.toOver ⟶ F.toOver)
    (m : ℚ) (deg : DegreeOnUnit q (hr.trans hf.symm) m) (x : Even F 1) :
    squareTwo R hr (pullQ q 1 x) = m * squareTwo F hf x := by
  have h := pushQ_test q 1 1 2 (by omega) (by omega) x (pullQ q 1 x)
  rw [trace_pull q (hr.trans hf.symm) (by omega) m deg] at h
  refine h.symm.trans ?_
  unfold squareTwo testQ pairing
  rw [map_smul, map_smul, smul_eq_mul]

theorem square_scale (S : Variety) (hs : S.complexDimension = 2)
    (r : ℚ) (u : Even S 1) :
    squareTwo S hs (r • u) = r^2 * squareTwo S hs u := by
  unfold squareTwo testQ pairing
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- S is the seed double plane, F the resolved fixed surface and R the
common resolution. The rational test vector plays the role of a
non-isotropic invariant transcendental class. The displayed equality of
leading Chern classes still has to be proved from the universal family. -/
structure CentralThree where
  S : Variety
  F : Variety
  R : Variety
  hs : S.complexDimension = 2
  hf : F.complexDimension = 2
  hr : R.complexDimension = 2
  connected : NativeConnected S
  σ : S.toOver ⟶ S.toOver
  π : R.toOver ⟶ S.toOver
  q : R.toOver ⟶ F.toOver
  birational_degree : DegreeOnUnit π (hr.trans hs.symm) 1
  quotient_degree : DegreeOnUnit q (hr.trans hf.symm) 3
  point : Variety
  hpoint : point.complexDimension = 0
  e : S.toOver ⟶ point.toOver
  P : point.toOver ⟶ S.toOver
  D : Even S 1
  E : Even S 1
  divisor : D ∈ S.geometricAlgebraicClasses 1
  x : Even S 1
  trans : KilledByCurves S x
  invariant : pullQ σ 1 x = x
  nonisotropic : squareTwo S hs x ≠ 0
  ρ : ℚ
  nonzero : ρ ≠ 0
  ch : Even (pairV S S) 2
  leading : ch - ρ • orbitFour S hs σ (e ≫ P) D E ∈ ExternalTerms S
  y : Even F 1
  fixedTrans : KilledByCurves F y
  separates : SeparatesDivisors R
  comparison : pullQ q 1 y - pullQ π 1 (actionFour S hs x (ρ⁻¹ • ch)) ∈
    R.geometricAlgebraicClasses 1

theorem central_pull_three (C : CentralThree) :
    pullQ C.q 1 C.y = pullQ C.π 1 ((3:ℚ) • C.x) := by
  have h := C.comparison
  rw [@mukai_mod_external C.S C.connected C.hs C.σ C.point C.hpoint
    C.e C.P C.D C.E C.x C.divisor C.trans C.invariant C.ρ C.nonzero C.ch C.leading] at h
  apply sub_eq_zero.mp
  apply C.separates _ h
  exact curve_annihilator_sub
    (pull_annihilator C.q (by rw [C.hf]; decide) (by rw [C.hr]; decide) C.y C.fixedTrans)
    (pull_annihilator C.π (by rw [C.hs]; decide) (by rw [C.hr]; decide) _
      (scalar_annihilator _ _ C.trans))

theorem central_square_three (C : CentralThree) :
    squareTwo C.F C.hf C.y = 3 * squareTwo C.S C.hs C.x := by
  have h := square_pull C.hr C.hf C.q 3 C.quotient_degree C.y
  rw [central_pull_three, square_pull C.hr C.hs C.π 1 C.birational_degree,
    square_scale] at h
  linarith

theorem central_multiplier_three (C : CentralThree) (c : ℚ)
    (prop : squareTwo C.F C.hf C.y = c * squareTwo C.S C.hs C.x) : c = 3 := by
  exact mul_right_cancel₀ C.nonisotropic (prop.symm.trans (central_square_three C))

end OG10Bridge
