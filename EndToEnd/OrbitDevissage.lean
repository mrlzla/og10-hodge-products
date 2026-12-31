module
import all OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Devissage
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Intersection

/-! Leading cycle of a twisted prime. The filtration argument generalizes
OpenAI's CycleClass.Devissage, Lead.fundamental, to finitely presented
modules. The pinned private implementation is imported for its proof. -/
noncomputable section
namespace OG10Bridge
open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
open K0 Lead
variable {k : Type} [Field k] (Y : SchFT k) (r : ℕ) [IsQuasiProjective Y.π]

private lemma leading_module {M : SheafM Y.X} (hm : M.FP)
    (h : supp M ⊆ deep Y r) :
    G0.resolve Y.X (G0.mk hm) - cycle Y r (lead Y r hm) ∈ filt Y.X (r+1) := by
  classical
  let q := QuotientAddGroup.mk' (filt Y.X (r+1))
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple Y.π
  apply (QuotientAddGroup.eq_zero_iff _).mp
  refine devissage (deep Y r) hL Y.π.coheight_lt_top
    (fun _ hn => q (G0.resolve _ (G0.mk hn) - cycle Y r (lead Y r hn))) ?_ ?_ ?_ M h hm
  · intro U N P i p e hn hu hv hp
    rw [G0.relation e hu hv hp, lead_add e hn hu hv hp, map_add, map_add,
      add_sub_add_comm, map_add]
  · intro N hN hn
    rw [show G0.mk hn = 0 from KGroup.mk_zero _ hN, lead_zero hN]
    simp
  · intro x hx
    change q (prime x - _) = 0
    rw [lead_point _ hx]
    split
    · rw [cycle_prime, sub_self, map_zero]
    · rename_i hne
      have hr : r ≤ Order.coheight x := hx (subset_closure rfl)
      rw [map_zero, sub_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (prime_mem (by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (lt_of_le_of_ne hr (Ne.symm hne))))

public theorem twisted_prime_mod_deeper (reg : KRegular Y.X)
    (x : Y.X) (hx : Order.coheight x = r) (L : Y.X.Line) :
    K0.twist L (prime x) - prime x ∈ filt Y.X (r+1) := by
  classical
  have hd : closure {x} ⊆ deep Y r := by
    intro y hy
    have le : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    exact hx.ge.trans (Order.coheight_anti le)
  have he := leading_module Y r ((closedMod_fp (pointIdeal x)).twist L)
    ((supp_point x).subset.trans hd)
  have hlead : lead Y r ((closedMod_fp (pointIdeal x)).twist L) =
      lead Y r (closedMod_fp (pointIdeal x)) := by rfl
  rw [hlead,lead_point _ hd,dite_eq_left hx,cycle_prime,← G0.twist_mk,
    reg.resolve_twist] at he
  exact he

end OG10Bridge
