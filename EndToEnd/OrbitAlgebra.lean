import OrbitThree
import Mathlib.RingTheory.AdjoinRoot

/-! The quotient surface as an affine algebra, including its ramified
locus on this chart. No irreducibility hypothesis on the base ring. -/
noncomputable section
namespace OG10Bridge
open Polynomial
set_option maxHeartbeats 900000

variable {R : Type} [CommRing R] (u : R)

abbrev cubicRing := AdjoinRoot (X^3 - C u)
abbrev cubicX : cubicRing u := AdjoinRoot.root _
abbrev embedBase := algebraMap R (cubicRing u)

theorem cubic_relation : (cubicX u)^3 = embedBase u u := by
  have he : aeval (cubicX u) (X^3 - C u) = (0 : cubicRing u) := by
    rw [cubicX, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simpa [map_sub, sub_eq_zero, embedBase] using he

def cubicBasis : PowerBasis R (cubicRing u) :=
  AdjoinRoot.powerBasis' (monic_X_pow_sub_C u (by decide : 3 ≠ 0))

theorem cubic_dim [Nontrivial R] : (cubicBasis u).dim = 3 := by
  rw [cubicBasis, AdjoinRoot.powerBasis'_dim, natDegree_X_pow_sub_C]

theorem cubic_rank [Nontrivial R] : Module.finrank R (cubicRing u) = 3 :=
  (cubicBasis u).finrank.trans (cubic_dim u)

variable (z : R) (hz : z^3 = 1)

def deck (hz : z^3 = 1) : cubicRing u →ₐ[R] cubicRing u :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R (cubicRing u)) (embedBase u z * cubicX u) (by
    change aeval (embedBase u z * cubicX u) (X^3-C u) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, ← map_pow, hz, map_one, one_mul,
      cubic_relation, sub_self])

theorem deck_root (hz : z^3 = 1) : deck u z hz (cubicX u) = embedBase u z * cubicX u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem deck_cube (hz : z^3 = 1) (x : cubicRing u) :
    deck u z hz (deck u z hz (deck u z hz x)) = x := by
  have he : (deck u z hz).comp ((deck u z hz).comp (deck u z hz)) = AlgHom.id R _ := by
    apply AdjoinRoot.algHom_ext
    change deck u z hz (deck u z hz (deck u z hz (cubicX u))) = cubicX u
    rw [deck_root, map_mul, map_mul, deck_root, map_mul, deck_root]
    simp only [embedBase, AlgHom.commutes]
    rw [show ∀ a b : cubicRing u, a*(a*(a*b)) = a^3*b by intros; ring,
        ← map_pow, hz, map_one, one_mul]
  exact DFunLike.congr_fun he x

theorem cubic_expansion [Nontrivial R] (x : cubicRing u) :
    ∃ a b c : R, x = embedBase u a + embedBase u b * cubicX u + embedBase u c * (cubicX u)^2 := by
  let e := finCongr (cubic_dim u)
  let B := (cubicBasis u).basis.reindex e
  have hb (i : Fin 3) : B i = (cubicX u)^i.val := by
    rw [show B = _ from rfl, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  refine ⟨B.repr x 0, B.repr x 1, B.repr x 2, ?_⟩
  have h := B.sum_repr x
  rw [Fin.sum_univ_three, hb, hb, hb] at h
  simpa [Algebra.smul_def, embedBase, add_assoc] using h.symm

/-- Fixed functions are exactly the pullbacks of functions on the quotient.
Averaging works over the ramification divisor as well. -/
theorem cubic_fixed [Nontrivial R] (hz : z^3 = 1) (hcycl : 1 + z + z^2 = 0)
    (inv3 : R) (hi : inv3*3 = 1) (x : cubicRing u) :
    deck u z hz x = x ↔ ∃ a : R, embedBase u a = x := by
  constructor
  · intro hx
    obtain ⟨a,b,c,he⟩ := cubic_expansion u x
    have trace : x + deck u z hz x + deck u z hz (deck u z hz x) = 3 * embedBase u a := by
      have h1 : 1 + embedBase u z + (embedBase u z)^2 = 0 := by
        simpa using congrArg (embedBase u) hcycl
      have h2 : (embedBase u z)^3 = 1 := by rw [← map_pow, hz, map_one]
      have h4 : 1 + (embedBase u z)^2 + (embedBase u z)^4 = 0 := by
        linear_combination h1 + embedBase u z * h2
      have fixed (v : R) : deck u z hz (embedBase u v) = embedBase u v :=
        (deck u z hz).commutes v
      rw [he]
      simp only [map_add, map_mul, map_pow, deck_root, fixed]
      linear_combination embedBase u b * cubicX u * h1 + embedBase u c * (cubicX u)^2 * h4
    rw [hx, hx] at trace
    have heq : (3:cubicRing u) * x = 3 * embedBase u a := by linear_combination trace
    have hinv : embedBase u inv3 * 3 = 1 := by
      simpa only [map_mul, map_one, map_ofNat] using congrArg (embedBase u) hi
    refine ⟨a, ?_⟩
    have h := congrArg (fun y => embedBase u inv3 * y) heq
    simpa only [← mul_assoc, hinv, one_mul] using h.symm
  · rintro ⟨a, rfl⟩
    exact (deck u z hz).commutes a

abbrev TU := Polynomial (Polynomial ℂ)
def quarticRHS : TU := X^4 + X^2 + C (X^6)
abbrev quotientRing := AdjoinRoot (X^2 - C quarticRHS)
abbrev baseU : quotientRing := algebraMap TU quotientRing X
abbrev baseT : quotientRing := algebraMap TU quotientRing (C X)
abbrev baseV : quotientRing := AdjoinRoot.root _
abbrev pencilRing := cubicRing baseU

instance quotient_nontrivial : Nontrivial quotientRing :=
  AdjoinRoot.nontrivial _ (by
    intro he
    have hn : (X^2 - C quarticRHS).natDegree = 2 := natDegree_X_pow_sub_C
    have h : (X^2 - C quarticRHS).natDegree ≤ 0 := natDegree_le_of_degree_le (le_of_eq he)
    omega)

theorem quadratic_relation :
    (AdjoinRoot.root (X^2-C u))^2 = algebraMap R (AdjoinRoot (X^2-C u)) u := by
  let v := AdjoinRoot.root (X^2-C u)
  have he : aeval v (X^2-C u) = (0 : AdjoinRoot (X^2-C u)) := by
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at he
  exact he

theorem quotient_equation_ring : baseV^2 = baseU^4 + baseU^2 + baseT^6 := by
  have he : baseV^2 = algebraMap TU quotientRing quarticRHS := quadratic_relation quarticRHS
  rw [he]
  let f := algebraMap TU quotientRing
  change f (X^4 + X^2 + C (X^6)) = _
  rw [map_add, map_add, map_pow, map_pow, map_pow, map_pow]

theorem pencil_equation_ring :
    (embedBase baseU baseV)^2 = cubicX baseU ^ 12 + cubicX baseU ^ 6 + (embedBase baseU baseT)^6 := by
  rw [← map_pow, quotient_equation_ring, map_add, map_add, map_pow, map_pow, map_pow,
    ← cubic_relation]
  ring

theorem pencil_free_rank : Module.finrank quotientRing pencilRing = 3 := cubic_rank baseU

def baseScalar : ℂ →+* quotientRing :=
  (algebraMap TU quotientRing).comp (C.comp C)

theorem pencil_invariants {ζ : ℂ} (hz : IsPrimitiveRoot ζ 3) (x : pencilRing) :
    deck baseU (baseScalar ζ) (by rw [← map_pow, hz.pow_eq_one, map_one]) x = x ↔
      ∃ a : quotientRing, embedBase baseU a = x := by
  refine cubic_fixed baseU (baseScalar ζ) _ ?_ (baseScalar (1/3)) ?_ x
  · have h : 1+ζ+ζ^2 = 0 := by
      simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by decide)
    simpa only [map_add, map_one, map_zero, map_pow] using congrArg baseScalar h
  · have h : (1/3:ℂ)*3 = 1 := by norm_num
    simpa only [map_mul, map_one, map_ofNat] using congrArg baseScalar h

end OG10Bridge
