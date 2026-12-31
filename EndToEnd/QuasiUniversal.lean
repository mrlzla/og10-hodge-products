import OrbitChern

/-! Detect a quasi-universal family after splitting the auxiliary bundle.
We ask for a K₀ filtration after pullback, never a formula for ch₂. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {k : Type} [Field k] {Y Z : SchFT k}
variable {H : Coh.{0} k ℚ} {c : H.C1}
local instance : ChernIdentities.{0} := ChernIdentities.assemblyStep

/-- X is the resolved class of the orbit family, U the class of the
tested sheaf, and determinant the determinant of its auxiliary bundle.
The auxiliary bundle need only split in K-theory after the test map. -/
structure QuasiTest (H : Coh.{0} k ℚ) (c : H.C1) (Y : SchFT k)
    (X U : K0 Y.X) (determinant : Y.X.Line) (ρ : ℕ) where
  Z : SchFT k
  smooth : SP Z
  f : Z ⟶ Y
  detects : Function.Injective (H.pull f (2 * ↑(2:ℕ)))
  roots : Fin ρ → Z.X.Line
  det : H.pull f 2 (c Y determinant) = ∑ i, c Z (roots i)
  filtration : K0.pull f.hom U =
    ∑ i, K0.twist (roots i) (K0.pull f.hom X)

theorem quasi_two (hy : SP Y) (pb : H.BundleFormula c SP)
    {X U : K0 Y.X} {determinant : Y.X.Line} {ρ : ℕ}
    (T : QuasiTest H c Y X U determinant ρ)
    (hr : H.ch c Y 0 X = 0) :
    H.ch c Y 2 U = (ρ : ℚ) • H.ch c Y 2 X +
      H.cup Y (show (2:ℤ)+2 = 2 * ↑(2:ℕ) by decide) (c Y determinant) (H.ch c Y 1 X) := by
  have pow := pb.splitting.power
  have h0 : H.ch c T.Z 0 (K0.pull T.f.hom X) = 0 := by
    rw [← pow.pull_ch T.smooth hy T.f, hr, map_zero]
  have hi (i : Fin ρ) :
      H.ch c T.Z 2 (K0.twist (T.roots i) (K0.pull T.f.hom X)) =
        H.ch c T.Z 2 (K0.pull T.f.hom X) +
          H.cup T.Z (show (2:ℤ)+2=2 * ↑(2:ℕ) by decide) (c T.Z (T.roots i))
            (H.ch c T.Z 1 (K0.pull T.f.hom X)) := by
    have e := pb.splitting.twist.ch_twist_sub_succ pow T.smooth (T.roots i) 1
      (K0.pull T.f.hom X) (fun j hj => by interval_cases j; exact h0)
    rw [map_sub] at e
    exact sub_eq_iff_eq_add'.mp e
  apply T.detects
  rw [map_add, map_smul, pb.pull_cup T.smooth hy T.f, T.det]
  erw [pow.pull_ch T.smooth hy T.f 2 U, pow.pull_ch T.smooth hy T.f 2 X,
    pow.pull_ch T.smooth hy T.f 1 X, T.filtration, map_sum]
  simp only [hi, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul, map_sum, LinearMap.sum_apply]

/-- A direct-sum/filtered auxiliary class is a special case requiring
no separate cohomological injectivity argument. -/
def splitQuasi (hy : SP Y) (pb : H.BundleFormula c SP) {X U : K0 Y.X}
    {determinant : Y.X.Line} {ρ : ℕ} (roots : Fin ρ → Y.X.Line)
    (det : c Y determinant = ∑ i, c Y (roots i))
    (fil : U = ∑ i, K0.twist (roots i) X) :
    QuasiTest H c Y X U determinant ρ where
  Z := Y
  smooth := hy
  f := 𝟙 Y
  detects := by rw [pb.pull_id hy]; exact Function.injective_id
  roots := roots
  det := by rw [pb.pull_id hy]; exact det
  filtration := by
    change K0.pull (𝟙 Y.X) U = ∑ i, K0.twist _ (K0.pull (𝟙 Y.X) X)
    simp only [K0.pull_id]
    exact fil

theorem quasi_orbit_formula (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D)
    {U : K0 Y.X} {determinant : Y.X.Line} {ρ : ℕ}
    (T : QuasiTest H c Y (orbitK D) U determinant ρ) :
    H.ch c Y 2 U =
      (ρ : ℚ) • ((∑ i, H.cycle c Y 2 (SFT.Cycles.prime (D.x i) (D.codim i))) +
        (-1/2 : ℚ) • H.cup Y (show (2:ℤ)+2=2 * ↑(2:ℕ) by decide) (c Y D.L) (c Y D.L)) +
      H.cup Y (show (2:ℤ)+2=2 * ↑(2:ℕ) by decide) (c Y determinant) (-c Y D.L) := by
  rw [quasi_two hy pb T (orbit_ch_zero hy D pb low), orbit_ch_two hy D pb low,
    orbit_ch_one hy D pb low]

end OG10Bridge
