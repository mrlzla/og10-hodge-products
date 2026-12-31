import QuasiUniversal

/-! Flat base change and a sheaf-level filtration for the auxiliary
bundle. The resolution induction is adapted from OpenAI's CycleClass
Resolution (PullTest.pull and CartFlat.flat, Apache 2.0). -/
noncomputable section
namespace OG10Bridge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000


variable {k : Type} [Field k] {Y Z : SchFT k}

theorem resolve_flat_pull (hy : SP Y) (hz : SP Z) (f : Z ⟶ Y)
    [Flat f.hom] {N : SheafM Y.X} (hN : N.FP) :
    K0.pull f.hom (G0.resolve Y.X (G0.mk hN)) =
      G0.resolve Z.X (G0.mk (pullfp f.hom hN)) := by
  let := hy.1
  let := hy.sqp.2
  have yr := resolves Y.π
  have zr := orbit_regular hz
  refine yr.induction (fun N hn => K0.pull f.hom (G0.resolve Y.X (G0.mk hn)) =
    G0.resolve Z.X (G0.mk (pullfp f.hom hn))) ?_ ?_ N hN
  · intro V hv
    rw [yr.regular.resolve_vb hv, K0.pull_mk]
    exact (zr.resolve_vb (pullvb f.hom hv)).symm
  · intro M V N i p e hv hm hn ih
    have e' := e.pull f.hom (fun x => by
      let := (f.hom.map𝒪 x).toAlgebra
      let : Module.Flat (Y.X.𝒪 (f.hom x)) (Z.X.𝒪 x) := Flat.stalkMap f.hom x
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (e.inj _))
    apply add_left_cancel (a := K0.pull f.hom (G0.resolve Y.X (G0.mk hm)))
    rw [← map_add, ← map_add, ← G0.relation e hm hv.fp hn, yr.regular.resolve_vb hv,
      K0.pull_mk, ih, ← map_add, ← G0.relation e' _ (pullvb f.hom hv).fp,
      zr.resolve_vb (pullvb f.hom hv)]

theorem sum_layers {W : Type*} [AddCommGroup W] {n : ℕ}
    (m : Fin (n+1) → W) (u : Fin n → W) (h0 : m 0 = 0)
    (step : ∀ i, m i.succ = m i.castSucc + u i) :
    m (Fin.last n) = ∑ i, u i := by
  have e : ∑ i : Fin n, m i.succ = (∑ i : Fin n, m i.castSucc) + ∑ i, u i := by
    simp only [step, Finset.sum_add_distrib]
  have h := (Fin.sum_univ_succ m).symm.trans (Fin.sum_univ_castSucc m)
  rw [h0,zero_add,e] at h
  exact (add_left_cancel h).symm

/-- After a flat splitting pullback, the successive quotients of the
tested sheaf are line twists of the pulled-back orbit family. -/
structure QuasiFiltration (D : CartierChain Y) (M : SheafM Y.X)
    (f : Z ⟶ Y) {ρ : ℕ} (roots : Fin ρ → Z.X.Line) where
  layer : Fin (ρ+1) → SheafM Z.X
  fp : ∀ i, (layer i).FP
  zero : ∀ z, Subsingleton (layer 0 z)
  finalIso : (layer (Fin.last ρ)).Equiv (f.hom.map𝒪.pullMod M)
  inclusion : ∀ i : Fin ρ, (layer i.castSucc).Hom (layer i.succ)
  quotient : ∀ i : Fin ρ, (layer i.succ).Hom ((f.hom.map𝒪.pullMod (D.M 6)).twist (roots i))
  exactStep : ∀ i, SES (inclusion i) (quotient i)

theorem filtered_K0 {ρ : ℕ} (hy : SP Y) (hz : SP Z) (D : CartierChain Y)
    {M : SheafM Y.X} (fp : M.FP) (f : Z ⟶ Y) [Flat f.hom]
    (roots : Fin ρ → Z.X.Line) (T : QuasiFiltration D M f roots) :
    K0.pull f.hom (G0.resolve Y.X (G0.mk fp)) =
      ∑ i, K0.twist (roots i) (K0.pull f.hom (orbitK D)) := by
  have he : G0.mk (pullfp f.hom fp) =
      ∑ i, G0.twist (roots i) (G0.mk (pullfp f.hom (D.fp 6))) := by
    rw [← G0.mk_equiv (T.fp (Fin.last ρ)) _ T.finalIso]
    apply sum_layers (fun j => G0.mk (T.fp j)) _
    · exact KGroup.mk_zero (q := ModSh.FP) _ T.zero
    · intro i
      rw [G0.twist_mk]
      exact G0.relation (T.exactStep i) _ _ _
  rw [resolve_flat_pull hy hz, he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(orbit_regular hz).resolve_twist]
  unfold orbitK resolvedStage
  rw [resolve_flat_pull hy hz]

theorem c1_product {H : Coh.{0} k ℚ} {c : H.C1} (pb : H.BundleFormula c SP)
    (hz : SP Z) {ρ : ℕ} (roots : Fin ρ → Z.X.Line) :
    c Z (∏ i, roots i) = ∑ i, c Z (roots i) := by
  classical
  generalize (Finset.univ : Finset (Fin ρ)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,firstChern_trivial hz pb]
  | insert x s hx ih => rw [Finset.prod_insert hx,Finset.sum_insert hx,pb.mul hz,ih]

def quasiTest_of_filtration {ρ : ℕ} {H : Coh.{0} k ℚ} {c : H.C1}
    (hy : SP Y) (hz : SP Z) (D : CartierChain Y) (pb : H.BundleFormula c SP)
    {M : SheafM Y.X} (fp : M.FP) (f : Z ⟶ Y) [Flat f.hom]
    (detect : Function.Injective (H.pull f (2*↑(2:ℕ))))
    (roots : Fin ρ → Z.X.Line) (N : Y.X.Line)
    (det : (f.hom.lineMap N).Isomorphic (∏ i, roots i))
    (T : QuasiFiltration D M f roots) :
    QuasiTest H c Y (orbitK D) (G0.resolve Y.X (G0.mk fp)) N ρ where
  Z := Z
  smooth := hz
  f := f
  detects := detect
  roots := roots
  det := by rw [pb.pull hz hy f, pb.iso hz det, c1_product pb hz]
  filtration := filtered_K0 hy hz D fp f roots T

end OG10Bridge
