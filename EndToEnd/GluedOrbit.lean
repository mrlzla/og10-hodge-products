import OverlapDescent

/-! Isomorphisms commute with both restrictions to the Laurent ideal. -/
noncomputable section
namespace OG10Bridge
open Polynomial
open scoped nonZeroDivisors
set_option maxHeartbeats 1300000


abbrev jointIdeal (t u v : ℂ) := (orbitNegative t u v).map (overlapZero t)

def restrictFirst {t u v : ℂ} (x : orbitNegative t u v) : jointIdeal t u v :=
  ⟨overlapZero t x.val, Ideal.mem_map_of_mem _ x.property⟩

def restrictLast {t u v : ℂ} (eq : jointIdeal t u v =
    Ideal.map (overlapInf t) (infinityIdeal t u v))
    (y : infinityIdeal t u v) : jointIdeal t u v :=
  ⟨overlapInf t y.val, by rw [eq]; exact Ideal.mem_map_of_mem _ y.property⟩

def GluedIso (t u v r s : ℂ) : Prop :=
  ∃ (l : orbitNegative t u v ≃ₗ[affineRing t] orbitNegative t r s)
    (d : infinityIdeal t u v ≃ₗ[infinityRing t] infinityIdeal t r s)
    (o : jointIdeal t u v ≃ₗ[overlapRing t] jointIdeal t r s)
    (h : jointIdeal t u v = Ideal.map (overlapInf t) (infinityIdeal t u v))
    (h' : jointIdeal t r s = Ideal.map (overlapInf t) (infinityIdeal t r s)),
    (∀ a, o (restrictFirst a) = restrictFirst (l a)) ∧
    (∀ b, o (restrictLast h b) = restrictLast h' (d b))

variable {t u v r s : ℂ}

theorem glued_compat (e : GluedIso t u v r s) : Nonempty (OrbitIso t u v r s) := by
  obtain ⟨l,d,o,h,h',hl,hr⟩ := e
  refine ⟨⟨l,d,?_⟩⟩
  intro m a b
  let k := lc t (LaurentPolynomial.T m)
  have he {u v : ℂ} (eq : jointIdeal t u v =
      Ideal.map (overlapInf t) (infinityIdeal t u v))
      (x : orbitNegative t u v) (y : infinityIdeal t u v) :
      OnOverlap t m x.val y.val ↔ k • restrictFirst x = restrictLast eq y := by
    rw [weighted_overlap,Subtype.ext_iff]
    rfl
  rw [he h, he h', ← o.injective.eq_iff, map_smul, hl, hr]

theorem glued_id (p : OrbitBase ℂ) : GluedIso p.t p.u p.v p.u p.v :=
  ⟨LinearEquiv.refl _ _, LinearEquiv.refl _ _, LinearEquiv.refl _ _,
    orbit_laurent_gluing p,orbit_laurent_gluing p,fun _ => rfl,fun _ => rfl⟩

theorem glued_fiber {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3)
    {p q : OrbitPt} (ht : t ≠ 0)
    (hp : onPencil t p.1 p.2) (hq : onPencil t q.1 q.2)
    (nx : p.1 ≠ 0) (ny : q.1 ≠ 0) (nw : p.2 ≠ 0) :
    GluedIso t (p.1^3) p.2 (q.1^3) q.2 ↔ q ∈ orbitSupport ζ p := by
  constructor
  · intro h
    exact (line_class_fiber hz ht hp hq nx ny nw).mp (glued_compat h)
  · intro h
    have e := (orbitSupport_mem hz nx q).mp h
    have a : q.1^3 = p.1^3 := congrArg Prod.fst e
    have b : q.2 = p.2 := by have hb := congrArg Prod.snd e; exact hb
    rw [a,b]
    exact glued_id (parameterPoint p hp ht nx nw)

end OG10Bridge
