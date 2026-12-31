import OrbitMukai
import CompositePeriod

/-! The three graph contribution, degree normalization and its descent.
These statements concern specified maps. An affine chart is not identified
with a projective variety by definition. -/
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

variable {T : Type} [AddCommGroup T] [Module ℚ T] {n : ℕ}

def markedPull (A : Marked T 2) (s : (space A).toOver ⟶ (space A).toOver) :
    T →ₗ[ℚ] Even (space A) 1 :=
  (Betti.Scheme.schemeBettiMap (ModuleCat.of ℚ ℚ) 2 s).hom.comp A.vector

/-- Only one symplectic period equation is needed for the action of s. -/
theorem invariant_marked (A : Marked T 2) (P : PeriodFrame T n)
    (s : (space A).toOver ⟶ (space A).toOver)
    (symp : periodValue P (space A) (markedPull A s) = periodValue P (space A) A.vector)
    (x : T) : pullQ s 1 (A.vector x) = A.vector x :=
  LinearMap.congr_fun (period_detects P (space A) _ _ symp) x

theorem central_orbit_cycle (A : Marked T 2) (ha : CurveMark A) (P : PeriodFrame T n)
    (s : (space A).toOver ⟶ (space A).toOver)
    (symp : periodValue P (space A) (markedPull A s) = periodValue P (space A) A.vector)
    (Z : Variety) (hz : Z.complexDimension = 0)
    (e : (space A).toOver ⟶ Z.toOver) (p : Z.toOver ⟶ (space A).toOver)
    (D E : Even (space A) 1) (hd : D ∈ (space A).geometricAlgebraicClasses 1)
    (he : E ∈ (space A).geometricAlgebraicClasses 1) :
    ∃ z : RatCycle (pairV (space A) (space A)) 2,
      (pairV (space A) (space A)).geometricCycleClassMap 2 z =
        orbitFour (space A) A.dim s (e ≫ p) D E ∧
      ∀ x : T, actionFour (space A) A.dim (A.vector x)
        ((pairV (space A) (space A)).geometricCycleClassMap 2 z) = (3:ℚ) • A.vector x := by
  obtain ⟨z,hz'⟩ := orbitFour_cycle (space A) A.dim s (e ≫ p) D E hd he
  refine ⟨z,hz',?_⟩
  intro x
  rw [hz']
  exact @orbitFour_action (space A) A.dim A.connected s Z hz e p D E _ hd
    ((ha _).mpr ⟨x, rfl⟩) (invariant_marked A P s symp x)

/-- A finite degree in Betti cohomology. For the quotient the intended
value is 3. This is separate from the rank of the affine algebra. -/
def DegreeOnUnit {R F : Variety} (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) (m : ℚ) : Prop :=
  pushQ b 0 0 (by rw [hd]) (UnitCap.cohomologyUnit R) = m • UnitCap.cohomologyUnit F

theorem trace_pull {R F : Variety} (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) (hf : 1 ≤ F.complexDimension)
    (m : ℚ) (hm : DegreeOnUnit b hd m) (x : Even F 1) :
    pushQ b 1 1 (by rw [hd]) (pullQ b 1 x) = m • x := by
  have h := pushQ_right b 1 0 0 (by rw [hd]) hf x (UnitCap.cohomologyUnit R)
  rw [cupQ_unit_one, show pushQ b 0 0 (by rw [hd]) (UnitCap.cohomologyUnit R) =
      m • UnitCap.cohomologyUnit F from hm] at h
  have hmul : cupQ F 0 1 (m • UnitCap.cohomologyUnit F) x =
      m • cupQ F 0 1 (UnitCap.cohomologyUnit F) x := by
    rw [cupQ_even, cupQ_even, map_smul, LinearMap.smul_apply]
  rw [hmul, cupQ_unit_one] at h
  exact h

theorem trace_injective {R F : Variety} (b : R.toOver ⟶ F.toOver)
    (hd : R.complexDimension = F.complexDimension) (hf : 1 ≤ F.complexDimension)
    (m : ℚ) (hm : DegreeOnUnit b hd m) (ne : m ≠ 0) : Function.Injective (pullQ b 1) := by
  intro x y he
  have eq := congrArg (pushQ b 1 1 (by rw [hd])) he
  rw [trace_pull b hd hf m hm, trace_pull b hd hf m hm] at eq
  exact smul_right_injective _ ne eq

/-- Nonvanishing can be tested after pulling back to a dominant cover of
the fixed surface. The two sides need only agree up to a divisor. -/
theorem nonzero_from_cover {A R F : Variety} (b : R.toOver ⟶ F.toOver)
    (a : R.toOver ⟶ A.toOver) (da : R.complexDimension = A.complexDimension)
    (ha : 1 ≤ A.complexDimension) (deg : DegreeOnUnit a da 1)
    (x : Even A 1) (nx : x ≠ 0) (hx : KilledByCurves A x) (sep : SeparatesDivisors A)
    (y : Even F 1) (h : pullQ b 1 y - (3:ℚ) • pullQ a 1 x ∈ R.geometricAlgebraicClasses 1) :
    y ≠ 0 := by
  intro hy
  subst y
  have h0 : pullQ b 1 0 = 0 := by simp [pullQ]
  rw [h0, zero_sub] at h
  have hx' : pullQ a 1 x ∈ R.geometricAlgebraicClasses 1 :=
    ((R.geometricAlgebraicClasses 1).smul_mem_iff (by norm_num : (3:ℚ) ≠ 0)).mp
      ((R.geometricAlgebraicClasses 1).neg_mem_iff.mp h)
  have hc := CycleOperations.CM.Construction.rational_pushforward_algebraic
    DimensionPreserving.Construction.cycleClass_proper_pushforward a (map_isProper a)
    1 1 (by rw [da]) _ hx'
  change pushQ a 1 1 (by rw [da]) (pullQ a 1 x) ∈ A.geometricAlgebraicClasses 1 at hc
  rw [trace_pull a da ha 1 deg, one_smul] at hc
  exact nx (sep x hc hx)

end OG10Bridge
