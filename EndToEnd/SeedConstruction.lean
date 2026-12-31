import ProjectedPeriod
import RootSplitting
import SurfacePeriods

/-! A sufficient construction for the geometric seed. The two maps are
manufactured from a projective presentation and a resolved surface.
Existence and the two period calculations are kept visible. -/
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

theorem realized_segre (P : PeriodFrame T n) {A : Marked T 2} {X : Marked T 10}
    (ha : CurveMark A) (hx : CurveMark X)
    (s : SegreData (pairV (space A) (space X)) →₀ ℚ)
    (h : MatchModuloDivisors P (space X)
      (kernelOn A X (surfaceClass _ _ A.dim s)) X.vector) :
    Realized A X (LinearEquiv.refl ℚ T) := by
  obtain ⟨z, hz⟩ := surfaceKernel (space A) (space X) A.dim s
  apply realized_projected P (by decide) ha hx z
  rwa [hz]

/-- The order-p orbit calculation can be made on one nonzero form.
The hypotheses separate a proportionality of forms from its normalization. -/
theorem orbit_normalization {p : ℕ} (hp : p ≠ 0) {X : Marked T 10} {F : Marked T 2}
    (c : ℚ) (hc : ∀ x y, F.q x y = c * X.q x y)
    (vol : ℂ) (hv : vol ≠ 0)
    (integration : (p : ℂ) * ((c : ℂ) * vol) = (p : ℂ)^2 * vol) :
    OG10.Sim X.q F.q p (LinearEquiv.refl ℚ T) := by
  have he : (c : ℂ) = (p : ℂ) :=
    OG10.restriction_multiplier _ _ _ (by exact_mod_cast hp) hv integration
  have he' : c = (p : ℚ) := by exact_mod_cast he
  intro x y
  exact (hc x y).trans (by rw [he'])

/-- Markings are chosen along the proposed isometries, so all periods
have the same coordinates. S is the given surface, A the moduli K3,
X the tenfold and F the surface obtained from the fixed component.
This contains no cycle witnesses or hypothesis on correspondence actions. -/
structure Placement (K3 : Marked T 2 → Prop) (S : Marked T 2) (p n : ℕ) where
  A : Marked T 2
  X : Marked T 10
  F : Marked T 2
  moduliK3 : K3 A
  fixedK3 : K3 F
  basis : Module.Basis (Fin n) ℚ T
  coeff : Fin n → ℂ
  modCurves : CurveMark A
  modLine : (space A).pureBettiSubspace 2 0 =
    Submodule.span ℂ {surfacePeriod (space A) coeff (fun k => A.vector (basis k))}
  srcPeriod : HasPeriod (frameOfSurface A modCurves basis coeff modLine) S
  tenPeriod : HasPeriod (frameOfSurface A modCurves basis coeff modLine) X
  fixedPeriod : HasPeriod (frameOfSurface A modCurves basis coeff modLine) F
  tenCurves : CurveMark X
  fixedCurves : CurveMark F
  placed : S.q = A.q
  mukai : A.q = X.q
  multiplier : ∀ x y, F.q x y = p * X.q x y

variable {K3 : Marked T 2 → Prop} {S : Marked T 2} {p : ℕ}

abbrev Placement.frame (D : Placement K3 S p n) :=
  frameOfSurface D.A D.modCurves D.basis D.coeff D.modLine

/-- Either a direct Segre expression or a splitting space for a
cohomological kernel. Both require only a projected period check. -/
def ModuliTest (D : Placement K3 S p n) : Prop :=
  (∃ s : SegreData (pairV (space D.A) (space D.X)) →₀ ℚ,
    MatchModuloDivisors D.frame (space D.X)
      (kernelOn D.A D.X (surfaceClass _ _ D.A.dim s)) D.X.vector) ∨
  (∃ a : KernelClass (space D.A) (space D.X),
    Nonempty (RootSplitting (pairV (space D.A) (space D.X))
      (cast (congrArg (fun k => Even (pairV (space D.A) (space D.X)) k) D.A.dim) a)) ∧
    MatchModuloDivisors D.frame (space D.X) (kernelOn D.A D.X a) D.X.vector)

/-- This needs actual maps from a smooth surface R and their period
calculation. No correspondence in the product is supplied. -/
def FixedTest (D : Placement K3 S p n) : Prop :=
  ∃ (R : Variety) (j : R.toOver ⟶ (space D.X).toOver)
    (b : R.toOver ⟶ (space D.F).toOver)
    (hd : R.complexDimension = (space D.F).complexDimension),
    MatchModuloDivisors D.frame (space D.F) (resolvedOn D.X D.F R j b hd) D.F.vector

theorem realize_legs (D : Placement K3 S p n) (hm : ModuliTest D)
    (hf : FixedTest D) (compare : IsometryInput S D.A) :
    Realized S D.X (LinearEquiv.refl ℚ T) ∧
    Realized D.X D.F (LinearEquiv.refl ℚ T) := by
  obtain ⟨R, j, b, hd, hj⟩ := hf
  let I := LinearEquiv.refl ℚ T
  have cmp : Realized S D.A I :=
    compare I (by intro x y; change D.A.q x y = 1 * S.q x y; rw [one_mul, D.placed])
      (common_period D.frame D.srcPeriod (show HasPeriod D.frame D.A from D.modLine))
  have moduli : Realized D.A D.X I := by
    rcases hm with ⟨s, hs⟩ | ⟨a, ⟨s⟩, hs⟩
    · exact realized_segre D.frame D.modCurves D.tenCurves s hs
    · exact realized_from_roots D.frame D.modCurves D.tenCurves a s hs
  have first : Realized S D.X I := realized_trans (by decide) (by decide) cmp moduli
  have second : Realized D.X D.F I := realized_resolved D.frame (by decide) (by decide)
    D.tenCurves D.fixedCurves R j b hd hj
  exact ⟨first, second⟩

/-- Two single-period tests and the K3 comparison produce the original
seed, including its two rational cycle witnesses and period compatibilities. -/
theorem seed_from_geometry (D : Placement K3 S p n) (hm : ModuliTest D)
    (hf : FixedTest D) (compare : IsometryInput S D.A) : Seed S K3 p := by
  let I := LinearEquiv.refl ℚ T
  obtain ⟨first, second⟩ := realize_legs D hm hf compare
  refine ⟨D.X, D.F, I, I, D.fixedK3, ?_, ?_,
    common_period D.frame D.srcPeriod D.tenPeriod,
    common_period D.frame D.tenPeriod D.fixedPeriod, first, second⟩
  · intro x y
    change D.X.q x y = 1 * S.q x y
    rw [one_mul, D.placed, D.mukai]
  · exact D.multiplier

/-- A pointwise version. Only the two K3 comparisons used at this point
are required. The isometry input is never applied to a tenfold. -/
theorem theorem_one_placed (D : Placement K3 S p n) (hm : ModuliTest D)
    (hf : FixedTest D) (compare : IsometryInput S D.A)
    (S₂ : Marked T 2) (finish : IsometryInput D.F S₂)
    (L : OG10.Operator T) (sim : OG10.Sim S.q S₂.q p L)
    (period : PeriodCompatible S S₂ L) : Realized S S₂ L := by
  let I := LinearEquiv.refl ℚ T
  obtain ⟨first, second⟩ := realize_legs D hm hf compare
  have simil : OG10.Sim S.q D.F.q p I := by
    intro x y
    rw [D.placed, D.mukai]
    exact D.multiplier x y
  have finalIso : Realized D.F S₂ L := finish L (OG10.cancel_sim simil sim)
    (fun m c v => (common_period D.frame D.fixedPeriod D.srcPeriod m c v).trans (period m c v))
  exact realized_trans (by decide) (by decide)
    (realized_trans (by decide) (by decide) first second) finalIso

end OG10Bridge
