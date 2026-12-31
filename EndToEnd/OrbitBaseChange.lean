import RelativeSheets

/-! The two ideal generators commute with changing the parameter ring.
On complex fibers identify the ideal of the three moving points. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 1000000

variable {B B' : Type} [CommRing B] [CommRing B']

def OrbitBase.change (p : OrbitBase B) (g : B →+* B') : OrbitBase B' where
  t := g p.t
  u := g p.u
  v := g p.v
  eqn := by simpa only [map_add, map_pow] using congrArg g p.eqn
  away := p.away.map g
  moving := by simpa only [map_mul,map_ofNat] using p.moving.map g
  endpoint := by simpa only [map_mul,map_ofNat,map_pow] using p.endpoint.map g

theorem pencil_map (g : B →+* B') (t : B) : (pencilF t).map g = pencilF (g t) := by
  simp [pencilF]

def chartMap (g : B →+* B') (t : B) :
    doubleRing (pencilF t) →+* doubleRing (pencilF (g t)) where
  toFun z := ⟨z.re.map g, z.im.map g⟩
  map_zero' := by ext <;> simp
  map_one' := by
    change (⟨Polynomial.map g 1, Polynomial.map g 0⟩ :
      doubleRing (pencilF (g t))) = ⟨1,0⟩
    rw [Polynomial.map_one,Polynomial.map_zero]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [pencil_map]

theorem chartMap_poly (g : B →+* B') (t : B) (p : B[X]) :
    chartMap g t (dx (pencilF t) p) = dx (pencilF (g t)) (p.map g) := by
  apply QuadraticAlgebra.ext <;> simp [chartMap,dx]

theorem chartMap_y (g : B →+* B') (t : B) :
    chartMap g t (dy (pencilF t)) = dy (pencilF (g t)) := by
  apply QuadraticAlgebra.ext <;> simp [chartMap,dy]

theorem moving_change (p : OrbitBase B) (g : B →+* B') :
    Ideal.map (chartMap g p.t) (sheetIdeal (movingSheet p)) =
      sheetIdeal (movingSheet (p.change g)) := by
  rw [sheetIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_sub, chartMap_poly, chartMap_y, chartMap_poly]
  simp only [sheetIdeal, movingSheet, OrbitBase.change, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rfl

theorem endpoint_change (p : OrbitBase B) (g : B →+* B') :
    Ideal.map (chartMap g p.t) (sheetIdeal (fixedSheet p)) =
      sheetIdeal (fixedSheet (p.change g)) := by
  rw [sheetIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    map_sub, chartMap_poly, chartMap_y, chartMap_poly]
  simp only [sheetIdeal, fixedSheet, OrbitBase.change, map_X, map_C, Polynomial.map_pow, map_pow]
  rw [← map_pow]
  rfl

def degreeSixIdeal (p : OrbitBase B) : Ideal (doubleRing (pencilF p.t)) :=
  sheetIdeal (movingSheet p) * sheetIdeal (fixedSheet p)^3

theorem degreeSix_change (p : OrbitBase B) (g : B →+* B') :
    Ideal.map (chartMap g p.t) (degreeSixIdeal p) = degreeSixIdeal (p.change g) := by
  rw [degreeSixIdeal,Ideal.map_mul,Ideal.map_pow,moving_change,endpoint_change]
  rfl

theorem degreeSix_invertible (p : OrbitBase B) :
    Module.Invertible (doubleRing (pencilF p.t)) (degreeSixIdeal p) := by
  let s := movingSheet p
  let t := fixedSheet p
  let A := doubleRing (pencilF p.t)
  let J (u : Sheet (pencilF p.t)) : Ideal A :=
    Ideal.span {dx _ u.d,dy _ + dx _ (C u.b)}
  let d (u : Sheet (pencilF p.t)) := dx (pencilF p.t) u.d
  apply invertible_of_regular_product (degreeSixIdeal p) (J s * J t ^ 3) (d s * d t ^ 3)
  · exact (Submonoid.mul_mem _ (dx_regular _ _ s.monic)
      (Submonoid.pow_mem _ (dx_regular _ _ t.monic) _))
  · change sheetIdeal s * sheetIdeal t ^ 3 * (J s * J t ^ 3) = _
    rw [mul_mul_mul_comm, ← mul_pow]
    have h (u : Sheet (pencilF p.t)) : sheetIdeal u * J u = Ideal.span {d u} :=
      sheet_product u
    rw [h,h,Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton]

def parameterPoint {t : ℂ} (p : OrbitPt) (h : onPencil t p.1 p.2)
    (ht : t ≠ 0) (hx : p.1 ≠ 0) (hv : p.2 ≠ 0) : OrbitBase ℂ where
  t := t
  u := p.1^3
  v := p.2
  eqn := (cubic_quotient_iff t p.1 p.2).mp h
  away := isUnit_iff_ne_zero.mpr (pow_ne_zero _ hx)
  moving := isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hv)
  endpoint := isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))

theorem moving_zero_set {ζ t : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {p : OrbitPt} (h : onPencil t p.1 p.2) (ht : t ≠ 0) (hx : p.1 ≠ 0) (hv : p.2 ≠ 0)
    (q : OrbitPt) :
    ((movingSheet (parameterPoint p h ht hx hv)).d.eval q.1 = 0 ∧
      q.2 = (movingSheet (parameterPoint p h ht hx hv)).b) ↔ q ∈ orbitSupport ζ p := by
  rw [orbitSupport_mem hz hx]
  simp [movingSheet,parameterPoint,orbitImage,sub_eq_zero]

end OG10Bridge
