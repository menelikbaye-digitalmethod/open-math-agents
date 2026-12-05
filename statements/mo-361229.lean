import Mathlib

/-!
# Finitely generated commutative rings with the same profinite completion

Source: https://mathoverflow.net/questions/361229
Credit: @petepp2

Let `R₁, R₂` be finitely generated commutative rings with isomorphic profinite completions
`R̂₁ ≅ R̂₂`. If `R₁` is a domain, must `R₂` be a domain as well?

The profinite completion of `R` is the inverse limit of the finite quotients `R / I`. We realize
it as the subring of `∏_I R / I` (over ideals `I` of finite index) of compatible families.
"Finitely generated" means finitely generated as a `ℤ`-algebra. We state the positive answer.
-/

namespace OMA.S_mo_361229

/-- Ideals of finite index. -/
def FinIdeal (R : Type) [CommRing R] : Type := {I : Ideal R // Finite (R ⧸ I)}

/-- The profinite completion: compatible families in `∏_I R / I`. -/
def profCompl (R : Type) [CommRing R] : Subring (∀ I : FinIdeal R, R ⧸ I.1) where
  carrier := {f | ∀ (I J : FinIdeal R) (h : I.1 ≤ J.1), Ideal.Quotient.factor h (f I) = f J}
  mul_mem' {a b} ha hb I J h := by simp only [Pi.mul_apply, map_mul, ha I J h, hb I J h]
  one_mem' I J h := by simp
  add_mem' {a b} ha hb I J h := by simp only [Pi.add_apply, map_add, ha I J h, hb I J h]
  zero_mem' I J h := by simp
  neg_mem' {a} ha I J h := by simp only [Pi.neg_apply, map_neg, ha I J h]

/-- MathOverflow 361229: if two finitely generated commutative rings have isomorphic profinite
completions and the first is a domain, then so is the second. -/
theorem main : ∀ (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂],
    Algebra.FiniteType ℤ R₁ → Algebra.FiniteType ℤ R₂ →
    Nonempty (profCompl R₁ ≃+* profCompl R₂) → IsDomain R₁ → IsDomain R₂ := by
  sorry

end OMA.S_mo_361229
