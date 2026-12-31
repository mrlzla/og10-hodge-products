import OrbitThree

/-! Effective divisors on the affine chart of the moving hyperelliptic
curve. The equalities concern divisors, before passage to Picard classes. -/
noncomputable section
namespace OG10Bridge
open scoped Classical
set_option maxHeartbeats 900000

def orbitSupport (ζ : ℂ) (p : OrbitPt) : Finset OrbitPt := Finset.univ.image (orbitList ζ p)
def orbitDivisor (ζ t : ℂ) (p : OrbitPt) : OrbitPt →₀ ℕ :=
  (∑ x ∈ orbitSupport ζ p, Finsupp.single x 1) + Finsupp.single (0,t^3) 3

def degreeOnChart : (OrbitPt →₀ ℕ) →+ ℕ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℕ)

theorem orbitSupport_mem {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {p : OrbitPt} (hp : p.1 ≠ 0) (q : OrbitPt) :
    q ∈ orbitSupport ζ p ↔ orbitImage q = orbitImage p := by
  rw [orbit_fiber hz _ q hp]
  simp [orbitSupport]

theorem orbit_degree_six {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    (t : ℂ) {p : OrbitPt} (hp : p.1 ≠ 0) :
    degreeOnChart (orbitDivisor ζ t p) = 6 := by
  have he (x : OrbitPt) (m : ℕ) : degreeOnChart (Finsupp.single x m) = m := by
    simp [degreeOnChart]
  have hc : (orbitSupport ζ p).card = 3 := by
    rw [orbitSupport, Finset.card_image_of_injective _ (orbit_injective hz _ hp)]
    simp
  simp [orbitDivisor, map_sum, he, hc]

theorem orbitDivisor_coeff (ζ t : ℂ) (p q : OrbitPt) :
    orbitDivisor ζ t p q = (if q ∈ orbitSupport ζ p then 1 else 0) +
      (if q = (0,t^3) then 3 else 0) := by
  simp [orbitDivisor, Finsupp.single_apply, eq_comm]

theorem orbitDivisor_on_curve {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {t : ℂ} {p : OrbitPt} (hp : p.1 ≠ 0) (h : onPencil t p.1 p.2)
    (q : OrbitPt) (hq : q ∈ (orbitDivisor ζ t p).support) : onPencil t q.1 q.2 := by
  by_cases e : q = (0,t^3)
  · subst q
    exact (fixed_endpoint t).1
  have hs : q ∈ orbitSupport ζ p := by
    by_contra hn
    simp [Finsupp.mem_support_iff, orbitDivisor_coeff, hn, e] at hq
  have he := (orbitSupport_mem hz hp q).mp hs
  rw [cubic_quotient_iff]
  change onQuotient t (orbitImage q).1 (orbitImage q).2
  rw [he]
  exact (cubic_quotient_iff _ _ _).mp h

theorem orbitDivisor_fiber {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (t : ℂ)
    {p q : OrbitPt} (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) :
    orbitDivisor ζ t p = orbitDivisor ζ t q ↔ orbitImage p = orbitImage q := by
  constructor
  · intro h
    have hc := DFunLike.congr_fun h p
    simp only [orbitDivisor_coeff, orbitSupport_mem hz hp,
      orbitSupport_mem hz hq] at hc
    by_contra hn
    simp [hn] at hc
  · intro he
    have hs : orbitSupport ζ p = orbitSupport ζ q := by
      ext z
      rw [orbitSupport_mem hz hp, orbitSupport_mem hz hq, he]
    rw [orbitDivisor, orbitDivisor, hs]

theorem orbitDivisor_fixed {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (t : ℂ)
    {p : OrbitPt} (hp : p.1 ≠ 0) :
    orbitDivisor ζ t (orbitStep ζ p) = orbitDivisor ζ t p := by
  have hn : ζ ≠ 0 := hz.ne_zero (by decide)
  exact (orbitDivisor_fiber hz t (mul_ne_zero hn hp) hp).mpr (orbit_invariant hz p)

theorem chart_symplectic {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    (x y w : ℂ) (a b : ℂ × ℂ) :
    doublePlane (ζ*x) (ζ⁻¹*y) w = doublePlane x y w ∧
    (ζ*x)*(ζ⁻¹*y) = x*y ∧
    bracket (ζ*a.1,ζ⁻¹*a.2) (ζ*b.1,ζ⁻¹*b.2) = bracket a b := by
  have he : ζ^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, hz.pow_eq_one, one_pow]
  have hn : ζ ≠ 0 := hz.ne_zero (by decide)
  refine ⟨by simp [doublePlane, mul_pow, inv_pow, he], ?_, ?_⟩
  · field_simp
  · unfold bracket
    dsimp
    field_simp

theorem orbit_chart_compat {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (x w : ℂ) :
    ((ζ*x), (ζ*x)^3*w) = orbitStep ζ (x,x^3*w) := by
  simp [orbitStep, mul_pow, hz.pow_eq_one]

/-- At the two ends of the conic the deck action has fixed lifts.
The parameter at infinity is 1/x and the second coordinate is v/x⁶. -/
theorem reciprocal_chart {t x v : ℂ} (hx : x ≠ 0) (h : onPencil t x v) :
    (v/x^6)^2 = 1+(x⁻¹)^6+t^6*(x⁻¹)^12 := by
  unfold onPencil at h
  rw [div_pow, h]
  field_simp

theorem endpoint_fixed_iff {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (p : OrbitPt) :
    orbitStep ζ p = p ↔ p.1 = 0 := by
  constructor
  · intro he
    have h : ζ*p.1 = p.1 := congrArg Prod.fst he
    by_contra hn
    exact (hz.ne_one (by decide)) (mul_right_cancel₀ hn (h.trans (one_mul _).symm))
  · intro h
    refine Prod.ext ?_ rfl
    simp [orbitStep, h]

theorem endpoints_over_zero (t v : ℂ) : onPencil t 0 v ↔ v = t^3 ∨ v = -(t^3) := by
  have ht : t^6 = (t^3)^2 := by ring
  simpa [onPencil, ht] using (sq_eq_sq_iff_eq_or_eq_neg (a := v) (b := t^3))

end OG10Bridge
