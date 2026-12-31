import SeedConstruction

/-! Bypass the intermediate marking. An algebraic first kernel and a
surface over its target give a correspondence on the two surfaces.
A single period calculation can be done after restriction. -/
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

/-- The action is expressed before choosing any cycle on A × F. -/
def throughOn (A : Marked T 2) (X : Variety) (F : Marked T 2) (R : Variety)
    (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space F).toOver)
    (hd : R.complexDimension = (space F).complexDimension)
    (a : KernelClass (space A) X) : T →ₗ[ℚ] Even (space F) 1 where
  toFun x := pushQ b 1 1 (by rw [hd]) (pullQ j 1 (actH2 _ _ a (A.vector x)))
  map_add' x y := by
    unfold actH2 pushQ pullQ
    simp only [cupQ_even, map_add]
  map_smul' r x := by
    unfold actH2 pushQ pullQ
    simp only [cupQ_even, map_smul, RingHom.id_apply]

/-- Supply geometric data, without any preexisting codimension-two
algebraic cycle on the surface product. -/
def GeometricClass (A : Marked T 2) (X : Variety) (a : KernelClass (space A) X) : Prop :=
  (∃ s, surfaceClass (space A) X A.dim s = a) ∨
    Nonempty (RootSplitting (pairV (space A) X)
      (cast (congrArg (fun k => Even (pairV (space A) X) k) A.dim) a))

theorem geometricClass_cycle (A : Marked T 2) (X : Variety)
    (a : KernelClass (space A) X) (h : GeometricClass A X a) :
    ∃ z : KernelCycle (space A) X, kernelClass (space A) X z = a := by
  rcases h with ⟨s, rfl⟩ | ⟨s⟩
  · exact surfaceKernel _ _ _ _
  have hh : 2 ≤ (pairV (space A) X).complexDimension := by
    rw [dim_pair]
    have hA : (space A).complexDimension = 2 := A.dim
    omega
  have aux : ∀ k (e : k = 2) (u : Even (pairV (space A) X) k),
      RootSplitting (pairV (space A) X)
        (cast (congrArg (fun j => Even (pairV (space A) X) j) e) u) →
      u ∈ (pairV (space A) X).geometricAlgebraicClasses k := by
    intro k e u
    subst k
    exact root_splitting_algebraic hh
  exact aux _ A.dim a s.some

/-- No form, Picard rank, marking, or Hodge-theoretic isometry for X
appears in this theorem. The comparison is on the two surfaces. -/
theorem through_period (P : PeriodFrame T n) (A F : Marked T 2)
    (ha : CurveMark A) (hf : CurveMark F)
    (X : Variety) [PathConnectedSpace X.analyticSpace] (hx : 1 ≤ X.complexDimension)
    (R : Variety) (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space F).toOver)
    (hd : R.complexDimension = (space F).complexDimension)
    (a : KernelClass (space A) X) (c : GeometricClass A X a)
    (check : MatchModuloDivisors P (space F) (throughOn A X F R j b hd a) F.vector) :
    Realized A F (LinearEquiv.refl ℚ T) := by
  obtain ⟨z, rfl⟩ := geometricClass_cycle A X a c
  have hF : 1 ≤ (space F).complexDimension := F.dim.symm ▸ (by decide : 1 ≤ 2)
  obtain ⟨w, hw⟩ := @compose_H2_cycles (space A) X (space F)
    A.connected (by assumption) F.connected hx hF z (resolvedKernel j b hd)
  apply realized_projected P (by decide) ha hf w
  have eq : kernelOn A F (kernelClass _ _ w) =
      throughOn A X F R j b hd (kernelClass _ _ z) := by
    apply LinearMap.ext
    intro x
    exact (hw (A.vector x)).trans (resolvedKernel_action j b hd hF _)
  rwa [eq]

/-- A relative replacement for the seed. The two K3s are marked using
the same coordinates, but no marked tenfold is part of the data. -/
structure SurfacePlacement (K3 : Marked T 2 → Prop) (S : Marked T 2) (p n : ℕ) where
  A : Marked T 2
  F : Marked T 2
  moduliK3 : K3 A
  fixedK3 : K3 F
  basis : Module.Basis (Fin n) ℚ T
  coeff : Fin n → ℂ
  modCurves : CurveMark A
  fixedCurves : CurveMark F
  modLine : (space A).pureBettiSubspace 2 0 =
    Submodule.span ℂ {surfacePeriod (space A) coeff (fun k => A.vector (basis k))}
  srcPeriod : HasPeriod (frameOfSurface A modCurves basis coeff modLine) S
  fixedPeriod : HasPeriod (frameOfSurface A modCurves basis coeff modLine) F
  placed : S.q = A.q
  multiplier : ∀ x y, F.q x y = p * A.q x y

variable {K3 : Marked T 2 → Prop} {S : Marked T 2} {p : ℕ}

abbrev SurfacePlacement.frame (D : SurfacePlacement K3 S p n) :=
  frameOfSurface D.A D.modCurves D.basis D.coeff D.modLine

def CompositeTest (D : SurfacePlacement K3 S p n) : Prop :=
  ∃ (X : Variety) (_ : NativeConnected X) (_ : X.complexDimension = 10)
    (R : Variety) (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space D.F).toOver)
    (hd : R.complexDimension = (space D.F).complexDimension)
    (a : KernelClass (space D.A) X),
    GeometricClass D.A X a ∧
    MatchModuloDivisors D.frame (space D.F) (throughOn D.A X D.F R j b hd a) D.F.vector

theorem theorem_one_composite (D : SurfacePlacement K3 S p n) (h : CompositeTest D)
    (compare : IsometryInput S D.A) (S₂ : Marked T 2) (finish : IsometryInput D.F S₂)
    (L : OG10.Operator T) (sim : OG10.Sim S.q S₂.q p L) (period : PeriodCompatible S S₂ L) :
    Realized S S₂ L := by
  obtain ⟨X, hc, hx, R, j, b, hd, a, g, h⟩ := h
  let I := LinearEquiv.refl ℚ T
  have first : Realized S D.A I :=
    compare I (by intro x y; change D.A.q x y = 1 * S.q x y; rw [one_mul, D.placed])
      (common_period D.frame D.srcPeriod (show HasPeriod D.frame D.A from D.modLine))
  have second : Realized D.A D.F I := @through_period T _ _ n D.frame D.A D.F
    D.modCurves D.fixedCurves X hc (by omega) R j b hd a g h
  have simil : OG10.Sim S.q D.F.q p I := by
    intro x y
    rw [D.placed]
    exact D.multiplier x y
  have finalIso : Realized D.F S₂ L := finish L (OG10.cancel_sim simil sim)
    (fun m c v => (common_period D.frame D.fixedPeriod D.srcPeriod m c v).trans (period m c v))
  exact realized_trans (by decide) (by decide)
    (realized_trans (by decide) (by decide) first second) finalIso

end OG10Bridge
