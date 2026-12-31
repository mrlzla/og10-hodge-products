import OrbitDevissage
import OrbitKTheory
import Mathlib.Tactic

/-! No Chern character, cycle comparison, or purity input. The geometric
content is a statement in the actual K-theory codimension filtration. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

variable {k : Type} [Field k] {Y : SchFT k}

theorem orbit_mod_three (hy : SP Y) (D : CartierChain Y) :
    orbitK D - (K0.line 1 - K0.line D.L + ∑ i, K0.prime (D.x i)) ∈ K0.filt Y.X 3 := by
  let := hy.sqp.2
  rw [orbitK_expansion hy,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  exact AddSubgroup.sum_mem _ (fun i _ =>
    twisted_prime_mod_deeper Y 2 (orbit_regular hy) (D.x i) (D.codim i) (D.twist i))

theorem twist_prime_pair (hy : SP Y) (x : Y.X) (hx : Order.coheight x = 2)
    (L M : Y.X.Line) :
    K0.twist L (K0.twist M (K0.prime x)) - K0.prime x ∈ K0.filt Y.X 3 := by
  let := hy.sqp.2
  have he : K0.twist L (K0.twist M (K0.prime x)) = K0.twist (L*M) (K0.prime x) := by
    have e : ∀ a : K0 Y.X, K0.twist L (K0.twist M a) = K0.twist (L*M) a := by
      intro a
      induction a using KGroup.induction with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | neg a ha => simp [ha]
      | mk N h =>
        change K0.twist L (K0.twist M (K0.mk h)) = K0.twist (L*M) (K0.mk h)
        rw [K0.twist_mk,K0.twist_mk,K0.twist_mk]
        exact K0.mk_eq _ _ (ModSh.twist_twist ..)
    exact e _
  rw [he]
  exact twisted_prime_mod_deeper Y 2 (orbit_regular hy) x hx (L*M)

/-- The only rank-dependent terms beyond the ρ graph copies are the
twisted support classes. This holds before any Betti realization. -/
theorem filtered_orbit_mod_three (hy : SP Y) (D : CartierChain Y)
    {ρ : ℕ} (roots : Fin ρ → Y.X.Line) :
    (∑ j, K0.twist (roots j) (orbitK D)) -
      ((∑ j, K0.twist (roots j) (K0.line 1 - K0.line D.L)) +
        ρ • ∑ i, K0.prime (D.x i)) ∈ K0.filt Y.X 3 := by
  have ht (M : Y.X.Line) :
      K0.twist M (orbitK D) -
        (K0.twist M (K0.line 1 - K0.line D.L) + ∑ i, K0.prime (D.x i)) ∈ K0.filt Y.X 3 := by
    rw [orbitK_expansion hy,map_add,map_sum,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    exact AddSubgroup.sum_mem _ (fun i _ => twist_prime_pair hy _ (D.codim i) M (D.twist i))
  have hs := AddSubgroup.sum_mem (K0.filt Y.X 3)
    (t := Finset.univ) (fun j _ => ht (roots j))
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin] using hs

end OG10Bridge
