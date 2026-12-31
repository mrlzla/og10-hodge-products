import PicardIncrements

/-! The three split graphs and three repeated fixed sections.
The construction is relative over the ring where the orbit splits. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000

theorem pair_factor {A : Type} [CommRing A] (a b y : A) (co : IsCoprime a b) :
    Ideal.span {a,y} * Ideal.span {b,y} = Ideal.span {a*b,y} := by
  let I := Ideal.span {a,y}
  let J := Ideal.span {b,y}
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro x h
    have hy : y ∈ Ideal.span {a*b,y} := Ideal.subset_span (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mul_mem_left _ _ hy
    · exact Ideal.mul_mem_right _ _ hy
    · exact Ideal.mul_mem_left _ _ hy
  · apply Ideal.span_le.mpr
    intro x h
    rcases (show x = a*b ∨ x = y by simpa using h) with rfl|hy
    · exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    · subst x
      obtain ⟨r,s,e⟩ := co
      have ha : a*y ∈ I*J :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      have hb : y*b ∈ I*J :=
        Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
      change y ∈ I*J
      have eq : r*(a*y) + s*(y*b) = y := by linear_combination y*e
      exact eq ▸ (I*J).add_mem ((I*J).mul_mem_left r ha) ((I*J).mul_mem_left s hb)

variable {B : Type} [CommRing B] {p : OrbitBase B}

/-- Pairwise separated roots over a splitting base. -/
structure SplitOrbit (p : OrbitBase B) where
  x : Fin 3 → B
  cubes : ∀ i, (x i)^3 = p.u
  apart : ∀ i j, i ≠ j → IsUnit (x i - x j)
  factor : (X-C (x 0)) * (X-C (x 1)) * (X-C (x 2)) = X^3-C p.u

def orbitPointSheet (s : SplitOrbit p) (i : Fin 3) : Sheet (pencilF p.t) where
  d := X - C (s.x i)
  b := p.v
  monic := monic_X_sub_C _
  unit := p.moving
  onCurve := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [pencilF,p.eqn]
    rw [show (s.x i)^12 = ((s.x i)^3)^4 by ring,
      show (s.x i)^6 = ((s.x i)^3)^2 by ring, s.cubes]
    ring

theorem three_point_ideals (s : SplitOrbit p) :
    sheetIdeal (orbitPointSheet s 0) * sheetIdeal (orbitPointSheet s 1) *
      sheetIdeal (orbitPointSheet s 2) = sheetIdeal (movingSheet p) := by
  let f := dx (pencilF p.t)
  have hc (i j : Fin 3) (h : i ≠ j) :
      IsCoprime (f (X-C (s.x i))) (f (X-C (s.x j))) :=
    (isCoprime_X_sub_C_of_isUnit_sub (s.apart i j h)).map f
  simp only [sheetIdeal,orbitPointSheet,movingSheet]
  rw [pair_factor _ _ _ (hc 0 1 (by decide)),pair_factor _ _ _
    ((hc 0 2 (by decide)).mul_left (hc 1 2 (by decide)))]
  rw [← map_mul,← map_mul,s.factor]

def allSheets (s : SplitOrbit p) : Fin 6 → Sheet (pencilF p.t) :=
  ![orbitPointSheet s 0, orbitPointSheet s 1, orbitPointSheet s 2,
    fixedSheet p, fixedSheet p, fixedSheet p]

def attachSections {A : Type} [CommRing A] (J : Fin 6 → LocalLine A) : Fin 7 → LocalLine A :=
  ![1, (J 0)⁻¹, (J 0)⁻¹*(J 1)⁻¹, (J 0)⁻¹*(J 1)⁻¹*(J 2)⁻¹,
    (J 0)⁻¹*(J 1)⁻¹*(J 2)⁻¹*(J 3)⁻¹, (J 0)⁻¹*(J 1)⁻¹*(J 2)⁻¹*(J 3)⁻¹*(J 4)⁻¹,
    (J 0)⁻¹*(J 1)⁻¹*(J 2)⁻¹*(J 3)⁻¹*(J 4)⁻¹*(J 5)⁻¹]

theorem attach_succ {A : Type} [CommRing A] (J : Fin 6 → LocalLine A) (i : Fin 6) :
    attachSections J i.succ = attachSections J i.castSucc * (J i)⁻¹ := by
  fin_cases i <;> simp [attachSections]

def orbitStage (s : SplitOrbit p) : Fin 7 → LocalLine (doubleRing (pencilF p.t)) :=
  attachSections (fun i => idealUnit (allSheets s i))

theorem orbitStage_step (s : SplitOrbit p) (i : Fin 6) :
    orbitStage s i.succ = orbitStage s i.castSucc * (idealUnit (allSheets s i))⁻¹ :=
  attach_succ _ _

theorem orbitStage_last (s : SplitOrbit p) :
    orbitStage s 6 = (idealUnit (movingSheet p))⁻¹ * (idealUnit (fixedSheet p))⁻¹ ^ 3 := by
  have he : idealUnit (orbitPointSheet s 0) * idealUnit (orbitPointSheet s 1) *
      idealUnit (orbitPointSheet s 2) = idealUnit (movingSheet p) := by
    apply Units.ext
    change idealImage _ _ * idealImage _ _ * idealImage _ _ =
      idealImage _ (sheetIdeal (movingSheet p))
    rw [← map_mul,← map_mul,three_point_ideals]
  have mi (a b : LocalLine (doubleRing (pencilF p.t))) : (a*b)⁻¹ = a⁻¹*b⁻¹ :=
    mul_inv a b
  rw [← he,mi,mi]
  simp [orbitStage,attachSections,allSheets,pow_succ,mul_assoc]

theorem orbitStage_pic (s : SplitOrbit p) :
    Submodule.unitsToPic (doubleRing (pencilF p.t)) (Localization (doubleRing (pencilF p.t))⁰)
      (orbitStage s 6) = orbitLine p := by
  rw [orbitStage_last,map_mul,map_pow,orbitLine,sheetPic_eq,sheetPic_eq]

theorem orbitStep_annihilator (s : SplitOrbit p) (i : Fin 6) (a : doubleRing (pencilF p.t)) :
    let U := orbitStage s i.castSucc
    let J := idealUnit (allSheets s i)
    (∀ x : (U*J⁻¹).val ⧸ stepSub U J, a • x = 0) ↔ a ∈ sheetIdeal (allSheets s i) :=
  step_annihilator _ _ _ rfl _

def splitOrbitOfPoint {t ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {w : OrbitPt} (hw : onPencil t w.1 w.2)
    (ht : t ≠ 0) (hx : w.1 ≠ 0) (hv : w.2 ≠ 0) :
    SplitOrbit (parameterPoint w hw ht hx hv) where
  x i := ζ^i.val * w.1
  cubes i := by
    change (ζ^i.val * w.1)^3 = w.1^3
    rw [mul_pow,← pow_mul,Nat.mul_comm i.val 3,pow_mul,hz.pow_eq_one,one_pow,one_mul]
  apart i j ne := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e =>
    ne (Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx e)))))
  factor := by
    have hc : 1 + ζ + ζ^2 = 0 := by
      simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide)
    have h1 := congrArg (C : ℂ →+* ℂ[X]) hc
    have h3 := congrArg (C : ℂ →+* ℂ[X]) hz.pow_eq_one
    simp only [map_add,map_one,map_pow,map_zero] at h1 h3
    change (X-C (ζ^0 * w.1)) * (X-C (ζ^1 * w.1)) * (X-C (ζ^2 * w.1)) = X^3-C (w.1^3)
    simp only [map_mul,map_pow,pow_zero,pow_one,map_one]
    linear_combination (-X^2*C w.1 + X*(C w.1)^2)*h1 +
      (X*(C w.1)^2 - (C w.1)^3)*h3

end OG10Bridge
