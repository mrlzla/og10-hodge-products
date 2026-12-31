import OrbitThree

/-! Quadratic forms from open period charts. No algebraicity input. -/
noncomputable section
namespace OG10Bridge
open Filter Topology
set_option maxHeartbeats 900000

variable {W : Type} [AddCommGroup W] [Module ℂ W]

def quadricArc (Q : LinearMap.BilinForm ℂ W) (e f v : W) (t : ℂ) :=
  e + t • v - (t^2 * Q v v / 2) • f

structure HyperbolicFrame (Q : LinearMap.BilinForm ℂ W) (e f : W) : Prop where
  sym : Q.IsSymm
  ee : Q e e = 0
  ff : Q f f = 0
  ef : Q e f = 1

variable {Q B : LinearMap.BilinForm ℂ W} {e f : W}

theorem arc_isotropic (h : HyperbolicFrame Q e f)
    (v : W) (he : Q e v = 0) (hf : Q f v = 0) (t : ℂ) :
    Q (quadricArc Q e f v t) (quadricArc Q e f v t) = 0 := by
  simp only [quadricArc, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, h.ee, h.ff, h.ef, he, hf, h.sym.eq v e, h.sym.eq v f, h.sym.eq f e]
  ring

/-- Only the germ along each displayed arc is used. -/
def NullGerm (Q B : LinearMap.BilinForm ℂ W) (e f : W) : Prop :=
  ∀ v, Q e v = 0 → Q f v = 0 →
    ∀ᶠ t : ℂ in 𝓝 0, B (quadricArc Q e f v t) (quadricArc Q e f v t) = 0

theorem germ_from_neighborhood [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
    (h : HyperbolicFrame Q e f) (localZero : ∀ᶠ w in 𝓝 e, Q w w = 0 → B w w = 0) :
    NullGerm Q B e f := by
  intro v he hf
  have hc : Continuous (quadricArc Q e f v) := by unfold quadricArc; fun_prop
  have ht := hc.tendsto 0
  rw [show quadricArc Q e f v 0 = e by simp [quadricArc]] at ht
  exact (ht.eventually localZero).mono fun t ht' => ht' (arc_isotropic h v he hf t)

theorem nearby_three {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℂ), P t) :
    ∃ t : ℂ, t ≠ 0 ∧ P t ∧ P (-t) ∧ P (2*t) := by
  have hn : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous (fun t : ℂ => -t)).tendsto 0
  have hd : Tendsto (fun t : ℂ => 2*t) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun t : ℂ => 2*t) := by fun_prop
    simpa only [mul_zero] using hh.tendsto 0
  have hz : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (hz.and (eventually_nhdsWithin_of_eventually_nhds
    (h.and ((hn.eventually h).and (hd.eventually h))))).exists

theorem null_at_base (h : NullGerm Q B e f) : B e e = 0 := by
  have hx := (h 0 (map_zero _) (map_zero _)).self_of_nhds
  simpa [quadricArc] using hx

theorem arc_coefficients (a b c t : ℂ) (ht : t ≠ 0)
    (h : ∀ u : ℂ, u = t ∨ u = -t ∨ u = 2*t → 2*u*a + u^2*b - u^3*c = 0) :
    a = 0 ∧ b = 0 := by
  have h1 := h t (by simp)
  have h2 := h (-t) (by simp)
  have h3 := h (2*t) (by simp)
  have eb : 2*t^2*b = 0 := by linear_combination h1 + h2
  have ea : 12*t*a = 0 := by linear_combination 6*h1 - 2*h2 - h3
  exact ⟨(mul_eq_zero.mp ea).resolve_left (mul_ne_zero (by norm_num) ht),
    (mul_eq_zero.mp eb).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))⟩

theorem arc_restriction (hb : B.IsSymm) (g : NullGerm Q B e f) (g' : NullGerm Q B f e)
    (v : W) (he : Q e v = 0) (hf : Q f v = 0) :
    B e v = 0 ∧ B v v = B e f * Q v v := by
  obtain ⟨t,ht,h1,h2,h3⟩ := nearby_three (g v he hf)
  have h := arc_coefficients (B e v) (B v v - B e f * Q v v) (Q v v * B f v) t ht (by
    intro u hu
    have hu' : B (quadricArc Q e f v u) (quadricArc Q e f v u) = 0 := by
      rcases hu with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    simp only [quadricArc, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hb.eq v e, hb.eq f e, hb.eq v f,
      null_at_base g, null_at_base g'] at hu'
    linear_combination hu')
  exact ⟨h.1, sub_eq_zero.mp h.2⟩

theorem null_germs_proportional (h : HyperbolicFrame Q e f) (hb : B.IsSymm)
    (g : NullGerm Q B e f) (g' : NullGerm Q B f e) (x y : W) :
    B x y = B e f * Q x y := by
  have diag (u : W) : B u u = B e f * Q u u := by
    let a := Q f u
    let b := Q e u
    let v := u - a • e - b • f
    have he : Q e v = 0 := by simp [v, b, h.ee, h.ef]
    have hf : Q f v = 0 := by simp [v, a, h.ff, h.sym.eq f e, h.ef]
    have hv := arc_restriction hb g g' v he hf
    have hw := (arc_restriction hb g' g v hf he).1
    have expand (w : W) (hw' : w = v + a • e + b • f) : B w w = B e f * Q w w := by
      rw [hw']
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h.ee, h.ff, h.ef, he, hf, h.sym.eq v e, h.sym.eq v f, h.sym.eq f e, hb.eq v e,
        hb.eq v f, hb.eq f e, hv.1, hv.2, hw, null_at_base g, null_at_base g']
      ring
    exact expand u (by unfold v; abel)
  have he := diag (x+y)
  simp only [map_add, LinearMap.add_apply, hb.eq y x, h.sym.eq y x] at he
  linear_combination (he - diag x - diag y) / 2

end OG10Bridge
