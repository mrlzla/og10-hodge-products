import OrbitKTheory
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BettiTrace
import Mathlib.Tactic

noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {k : Type} [Field k] {Y : SchFT k}
variable {H : Coh.{0} k ℚ} {c : H.C1}

local instance : ChernIdentities.{0} := ChernIdentities.assemblyStep

/-- Only the first two lower-character vanishings at the specified
codimension-two primes are used. -/
def SectionLow (H : Coh.{0} k ℚ) (c : H.C1) (D : CartierChain Y) : Prop :=
  ∀ i j, j < 2 → H.ch c Y j (K0.prime (D.x i)) = 0

theorem sectionLow_of_strong (hy : SP Y) (D : CartierChain Y)
    {tr : H.Trace} (h : H.Strong c tr) : SectionLow H c D := by
  intro i j hj
  apply h.ch_low hy
  have he : cod Y (D.x i) = 2 := by rw [cod,D.codim]; rfl
  omega

theorem twisted_prime_leading (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D) (i : Fin 6)
    (j : ℕ) (hj : j ≤ 2) :
    H.ch c Y j (K0.twist (D.twist i) (K0.prime (D.x i))) =
      H.ch c Y j (K0.prime (D.x i)) := by
  have h := pb.splitting.twist.ch_twist_sub_eq_zero pb.splitting.power
    hy (D.twist i) j (K0.prime (D.x i)) (fun l hl => low i l (by omega))
  rwa [map_sub,sub_eq_zero] at h

theorem orbit_ch_expansion (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D)
    (j : ℕ) (hj : j ≤ 2) :
    H.ch c Y j (orbitK D) =
      (H.ch c Y j (K0.line 1) - H.ch c Y j (K0.line D.L)) +
        ∑ i, H.ch c Y j (K0.prime (D.x i)) := by
  rw [orbitK_expansion hy, map_add, map_sub, map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    twisted_prime_leading hy D pb low i j hj)

theorem orbit_ch_zero (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D) :
    H.ch c Y 0 (orbitK D) = 0 := by
  rw [orbit_ch_expansion hy D pb low 0 (by decide), pb.splitting.power.ch_zero_line hy,
    pb.splitting.power.ch_zero_line hy, sub_self, zero_add]
  exact Finset.sum_eq_zero fun i _ => low i 0 (by decide)

theorem firstChern_trivial (hy : SP Y) (pb : H.BundleFormula c SP) :
    c Y 1 = 0 := by
  have h := pb.mul hy 1 1
  rw [one_mul] at h
  exact add_left_cancel (show c Y 1 + c Y 1 = c Y 1 + 0 from h.symm.trans (add_zero _).symm)

theorem orbit_ch_one (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D) :
    H.ch c Y 1 (orbitK D) = -c Y D.L := by
  rw [orbit_ch_expansion hy D pb low 1 (by decide), pb.splitting.power.ch_one_line hy,
    pb.splitting.power.ch_one_line hy, firstChern_trivial hy pb, zero_sub,
    Finset.sum_eq_zero (fun i _ => low i 1 (by decide)),add_zero]

theorem line_ch_two (hy : SP Y) (pb : H.BundleFormula c SP) (L : Y.X.Line) :
    H.ch c Y 2 (K0.line L) =
      (1/2 : ℚ) • H.cup Y (show (2:ℤ) + 2 = 2 * ↑(2:ℕ) by norm_num) (c Y L) (c Y L) := by
  rw [pb.splitting.power.ch_line hy, H.pow_succ Y _ 1 _ (show (↑(1:ℕ) : ℤ)*2 = 2 by norm_num),
    H.pow_one]
  norm_num [Nat.factorial,one_div]

/-- Leading term for six Cartier increments. The earlier twists, even on
a repeatedly added graph, do not occur in this formula. -/
theorem orbit_ch_two (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D) :
    H.ch c Y 2 (orbitK D) =
      (∑ i, H.cycle c Y 2 (SFT.Cycles.prime (D.x i) (D.codim i))) +
        (-1/2 : ℚ) • H.cup Y (show (2:ℤ) + 2 = 2 * ↑(2:ℕ) by norm_num) (c Y D.L) (c Y D.L) := by
  rw [orbit_ch_expansion hy D pb low 2 le_rfl, line_ch_two hy pb, line_ch_two hy pb,
    firstChern_trivial hy pb]
  simp only [H.cycle_prime, map_zero, smul_zero, zero_sub,
    neg_div, neg_smul]
  exact add_comm _ _

/-- Degree four of a base twist of a rank-zero sheaf. -/
theorem orbit_ch_base_twist (hy : SP Y) (D : CartierChain Y)
    (pb : H.BundleFormula c SP) (low : SectionLow H c D) (M : Y.X.Line) :
    H.ch c Y 2 (K0.twist M (orbitK D)) = H.ch c Y 2 (orbitK D) +
      H.cup Y (show (2:ℤ) + 2 = 2 * ↑(2:ℕ) by norm_num) (c Y M) (-c Y D.L) := by
  have h := pb.splitting.twist.ch_twist_sub_succ pb.splitting.power hy M 1 (orbitK D)
    (fun j hj => by interval_cases j; exact orbit_ch_zero hy D pb low)
  rw [map_sub,orbit_ch_one hy D pb low] at h
  exact sub_eq_iff_eq_add'.mp h

end OG10Bridge
