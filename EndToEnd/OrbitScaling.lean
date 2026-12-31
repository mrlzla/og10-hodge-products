import CompositePeriod

/-! A rational rescaling changes neither kind of geometric certificate. -/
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

theorem scale_root_data (Y : Variety) (a : Even Y 2) (s : RootSplitting Y a) (r : ℚ) :
    Nonempty (RootSplitting Y (r • a)) := by
  refine ⟨{ P := s.P, π := s.π, k := s.k, dim := s.dim,
            test := s.test, test_alg := s.test_alg, degree := s.degree, nonzero := s.nonzero,
            trace_eq := s.trace_eq, count := s.count, roots := s.roots, hodge := s.hodge,
            weights := fun i => r*s.weights i, split := ?_ }⟩
  have he : pullQ s.π 2 (r • a) = r • pullQ s.π 2 a := by simp [pullQ]
  rw [he, s.split, Finset.smul_sum]
  simp only [mul_smul]

theorem virtualSegre_scale (Y : Variety) (r : ℚ) (s : SegreData Y →₀ ℚ) :
    virtualSegre (r • s) = r • virtualSegre s := by
  have eq (z : SegreData Y →₀ ℚ) :
      virtualSegre z = Finsupp.linearCombination ℚ (segreExpression (Y := Y)) z := rfl
  rw [eq, eq, map_smul]

theorem geometric_scale (A : Marked T 2) (X : Variety) (a : KernelClass (space A) X)
    (h : GeometricClass A X a) (r : ℚ) : GeometricClass A X (r • a) := by
  rcases h with ⟨s,rfl⟩ | h
  · left
    refine ⟨r • s, ?_⟩
    have eq : ∀ (k : ℕ) (e : 2 = k),
        cast (congrArg (fun t => Even (pairV (space A) X) t) e) (virtualSegre (r • s)) =
          r • cast (congrArg (fun t => Even (pairV (space A) X) t) e) (virtualSegre s) := by
      intro k e
      subst k
      exact virtualSegre_scale _ _ _
    exact eq _ A.dim.symm
  · right
    have eq : ∀ (k : ℕ) (e : k = 2) (x : Even (pairV (space A) X) k),
        cast (congrArg (fun t => Even (pairV (space A) X) t) e) (r • x) =
          r • cast (congrArg (fun t => Even (pairV (space A) X) t) e) x := by
      intro k e x
      subst k
      rfl
    rw [eq _ A.dim a]
    exact scale_root_data _ _ h.some r

theorem throughOn_scale (A : Marked T 2) (X : Variety) (F : Marked T 2) (R : Variety)
    (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space F).toOver)
    (hd : R.complexDimension = (space F).complexDimension)
    (a : KernelClass (space A) X) (r : ℚ) :
    throughOn A X F R j b hd (r • a) = r • throughOn A X F R j b hd a := by
  apply LinearMap.ext
  intro t
  change pushQ b 1 1 _ (pullQ j 1 (actH2 _ _ (r • a) (A.vector t))) =
    r • pushQ b 1 1 _ (pullQ j 1 (actH2 _ _ a (A.vector t)))
  rw [act_smul]
  simp only [pushQ, pullQ, map_smul]

variable {K3 : Marked T 2 → Prop} {S : Marked T 2} {p : ℕ}

theorem composite_of_multiple (D : SurfacePlacement K3 S p n)
    (X : Variety) (hc : NativeConnected X) (hx : X.complexDimension = 10)
    (R : Variety) (j : R.toOver ⟶ X.toOver) (b : R.toOver ⟶ (space D.F).toOver)
    (hd : R.complexDimension = (space D.F).complexDimension)
    (a : KernelClass (space D.A) X) (g : GeometricClass D.A X a)
    (r : ℚ) (hr : r ≠ 0) (e : throughOn D.A X D.F R j b hd a = r • D.F.vector) :
    CompositeTest D := by
  refine ⟨X,hc,hx,R,j,b,hd,r⁻¹ • a,geometric_scale _ _ _ g _,?_⟩
  rw [throughOn_scale, e, inv_smul_smul₀ hr]
  exact exact_period_match _ _ _ _ rfl

end OG10Bridge
