import OrbitIdeal

/-! Isomorphism detection for the actual invertible ideals on the two
charts. Preservation of overlap is imposed for every section pair. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1500000

variable {t u v r s : ℂ}

/-- Isomorphisms of the two ideal presentations of O(−D−3P) that
preserve the Laurent transition on the overlap in both directions. -/
structure OrbitIso (t u v r s : ℂ) where
  zero : orbitNegative t u v ≃ₗ[affineRing t] orbitNegative t r s
  inf : infinityIdeal t u v ≃ₗ[infinityRing t] infinityIdeal t r s
  glue : ∀ (m : ℕ) (a : orbitNegative t u v) (b : infinityIdeal t u v),
    OnOverlap t m a.val b.val ↔ OnOverlap t m (zero a).val (inf b).val

def orbitImageSection (e : OrbitIso t u v r s) : orbitNegative t r s :=
  e.zero (firstSection t u v)

theorem section_degree (e : OrbitIso t u v r s) :
    (orbitImageSection e).val.re.natDegree ≤ 6 ∧
    (orbitImageSection e).val.im.natDegree ≤ 0 := by
  let a := (orbitImageSection e).val
  let b : infinityIdeal t u v := ⟨dx _ (endD u),Ideal.subset_span (by simp)⟩
  have he : OnOverlap t 6 a (e.inf b).val :=
    (e.glue _ _ b).mp (overlap_first t u)
  constructor
  · by_contra! h
    have hz : a.re = 0 := no_negative_degree a.re (e.inf b).val.re 6 0
      (by change 6 < a.re.natDegree at h; omega) (fun z hn => by simpa using (he z hn).1)
    change 6 < a.re.natDegree at h
    simp [hz] at h
  · by_contra! h
    have hz : a.im = 0 := no_negative_degree a.im (e.inf b).val.im 6 6
      (by change 0 < a.im.natDegree at h; omega) (fun z hn => (he z hn).2)
    change 0 < a.im.natDegree at h
    simp [hz] at h

theorem opposite_zero (e : OrbitIso t u v r s) (x w : ℂ) (h : onPencil t x w)
    (hz : affinePoint t x w h (firstSection t u v).val = 0)
    (g : orbitNegative t u v) (hg : affinePoint t x w h g.val ≠ 0) :
    affinePoint t x w h (orbitImageSection e).val = 0 := by
  have eq := congrArg (affinePoint t x w h)
    (hom_cross e.zero.toLinearMap (firstSection t u v) g)
  rw [map_mul,map_mul,hz,zero_mul,eq_comm] at eq
  exact (mul_eq_zero.mp eq).resolve_left hg

theorem section_im_zero (e : OrbitIso t u v r s) (ht : t ≠ 0) (hu : u ≠ 0) :
    (orbitImageSection e).val.im = 0 := by
  let a := (orbitImageSection e).val
  have h : onPencil t 0 (-(t^3)) := (endpoints_over_zero _ _).mpr (Or.inr rfl)
  have he := opposite_zero e 0 _ h (by
    simp only [firstSection, affinePoint_dx]; simp) (thirdSection t u v)
    (by
      simp only [thirdSection, map_mul, map_pow, map_sub, affinePoint_dx, affinePoint_dy,
        eval_X,eval_C]
      have h3 : -(t^3)-t^3 ≠ 0 := by
        intro eq
        apply pow_ne_zero 3 ht
        linear_combination -eq / 2
      simpa using mul_ne_zero (show (0:ℂ)^3-u ≠ 0 by simpa) (pow_ne_zero 3 h3))
  change eval 0 a.re + eval 0 a.im * -(t^3) = 0 at he
  obtain ⟨p,hp⟩ := thick_point t r s ht (orbitImageSection e)
  have hq := congrArg (eval (0:ℂ)) hp
  change eval 0 (a.re+a.im*C (t^3)) = eval 0 (X^3*p) at hq
  simp at hq
  have h0 : eval 0 a.im * t^3 = 0 := by linear_combination (hq-he)/2
  have h1 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 3 ht)
  change a.im = 0
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (section_degree e).2),
    coeff_zero_eq_eval_zero,h1,map_zero]

theorem section_multiple (e : OrbitIso t u v r s) (ht : t ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h : onQuotient t u v) :
    ∃ k : ℂ, k ≠ 0 ∧ (orbitImageSection e).val =
      dx (pencilF t) (C k) * (firstSection t u v).val := by
  let a := (orbitImageSection e).val
  have hi : a.im = 0 := section_im_zero e ht hu
  have nz : a ≠ 0 := by
    intro he
    have hz : e.zero (firstSection t u v) = 0 := Subtype.ext he
    have eq := e.zero.injective (hz.trans (map_zero e.zero).symm)
    exact first_nonzero _ _ _ (congrArg Subtype.val eq)
  have nr : a.re ≠ 0 := by intro he; exact nz (QuadraticAlgebra.ext he hi)
  have hd := thick_point t r s ht (orbitImageSection e)
  change X^3 ∣ a.re + a.im * C (t^3) at hd
  rw [hi,zero_mul,add_zero] at hd
  obtain ⟨p,hp⟩ := hd
  have np : p ≠ 0 := by intro ee; exact nr (by rw [hp,ee,mul_zero])
  have deg : a.re.natDegree ≤ 6 := (section_degree e).1
  rw [hp,natDegree_mul (pow_ne_zero _ X_ne_zero) np,natDegree_X_pow] at deg
  let d : ℂ[X] := X^3-C u
  have nd : d.Monic := monic_X_pow_sub_C _ (by decide)
  have sep : d.Separable := separable_X_pow_sub_C _ (by norm_num) hu
  have div : d ∣ p := by
    apply (IsAlgClosed.splits d).dvd_of_roots_le_roots nd.ne_zero
    apply (Multiset.le_iff_subset (nodup_roots sep)).mpr
    intro x hx
    have ex : x^3 = u := by simpa [IsRoot,d,sub_eq_zero] using (mem_roots nd.ne_zero).mp hx
    have hy : onPencil t x (-v) := by
      rw [cubic_quotient_iff,ex]
      simpa [onQuotient] using h
    have he := opposite_zero e x _ hy
      (by simp [firstSection,affinePoint_dx,ex]) (secondSection t u v)
      (by
        have hne : -v-v ≠ 0 := by intro ee; apply hv; linear_combination -ee/2
        simp only [secondSection,map_mul,map_sub,affinePoint_dx,affinePoint_dy,
          eval_C,eval_pow,eval_X,ex]
        exact mul_ne_zero hne hu)
    change eval x a.re + eval x a.im * -v = 0 at he
    rw [hi,hp,eval_zero,zero_mul,add_zero,eval_mul,eval_pow,eval_X,ex] at he
    exact (mem_roots np).mpr ((mul_eq_zero.mp he).resolve_left hu)
  obtain ⟨q,hq⟩ := div
  rw [hq,natDegree_mul nd.ne_zero (by intro eq; apply np; rw [hq,eq,mul_zero]),
    show d.natDegree = 3 from natDegree_X_pow_sub_C] at deg
  have eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  refine ⟨q.coeff 0, ?_, ?_⟩
  · intro hn
    apply np
    rw [hq,eq,hn,map_zero,mul_zero]
  · change a = dx _ _ * dx _ _
    rw [← map_mul]
    apply QuadraticAlgebra.ext
    · change a.re = C (q.coeff 0) * (d*X^3)
      rw [hp,hq,← eq]
      ring
    · exact hi

end OG10Bridge
