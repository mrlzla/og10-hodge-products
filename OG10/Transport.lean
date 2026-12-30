import Mathlib.Tactic

/-! Algebraic composition on marked spaces. The predicate of realized operators,
its closure law, and the geometric realization inputs are parameters. -/
namespace OG10
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
abbrev Operator (V : Type*) [AddCommGroup V] [Module ℚ V] := V ≃ₗ[ℚ] V
abbrev Pairing (V : Type*) [AddCommGroup V] [Module ℚ V] := V →ₗ[ℚ] V →ₗ[ℚ] ℚ

def Sim (q q' : Pairing V) (p : ℚ) (L : Operator V) : Prop :=
  ∀ x y, q' (L x) (L y) = p * q x y

theorem compose_sim {q₁ q₂ q₃ : Pairing V} {p q : ℚ} {L R : Operator V}
    (l : Sim q₁ q₂ p L) (r : Sim q₂ q₃ q R) :
    Sim q₁ q₃ (p*q) (L.trans R) := by
  intro x y
  simp only [LinearEquiv.trans_apply, r _ _, l _ _]
  ring

theorem cancel_sim {q₁ q₂ q₃ : Pairing V} {p : ℚ} {C L : Operator V}
    (c : Sim q₁ q₂ p C) (l : Sim q₁ q₃ p L) :
    Sim q₂ q₃ 1 (C.symm.trans L) := by
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, l, one_mul]
  simpa using (c (C.symm x) (C.symm y)).symm

/-- Once a seed and an isometry to the second moduli presentation
are realized, one final isometry of K3 spaces suffices. -/
theorem realize {q₁ qX qF q₂ : Pairing V} {p : ℚ}
    {X F L : Operator V}
    (algebraic : Pairing V → Pairing V → Operator V → Prop)
    (closed : ∀ q r s : Pairing V, ∀ U W : Operator V,
      algebraic q r U → algebraic r s W → algebraic q s (U.trans W))
    (hX : Sim q₁ qX 1 X) (hF : Sim qX qF p F) (hL : Sim q₁ q₂ p L)
    (aX : algebraic q₁ qX X) (aF : algebraic qX qF F)
    (last : Sim qF q₂ 1 ((X.trans F).symm.trans L) →
      algebraic qF q₂ ((X.trans F).symm.trans L)) :
    algebraic q₁ q₂ L := by
  have c : Sim q₁ qF p (X.trans F) := by simpa using compose_sim hX hF
  have h := closed _ _ _ _ _ (closed _ _ _ _ _ aX aF) (last (cancel_sim c hL))
  have eq : (X.trans F).trans ((X.trans F).symm.trans L) = L := by
    ext v
    simp
  rwa [eq] at h

end OG10
