import Mathlib

/-! # Self-dual integral transform
https://mathoverflow.net/questions/321900

On a complex space preserved by a linear transform, a fixed linear involution `R` models a sign reflection of the argument; set `R` to the identity for an unchanged inverse formula. The left side says `R ∘ T` is a two-sided inverse. The right side characterizes all such operators by a unique four-eigenspace decomposition, with the specified reflection parity.
-/
namespace OMA.S_mo_321900

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℂ V]
    (T R : V →ₗ[ℂ] V),
    (∀ x, R (R x) = x) →
    (((∀ x, R (T (T x)) = x) ∧ (∀ x, T (R (T x)) = x)) ↔
      ∀ x : V, ∃! p : V × V × V × V,
        x = p.1 + p.2.1 + p.2.2.1 + p.2.2.2 ∧
        T p.1 = p.1 ∧ T p.2.1 = -p.2.1 ∧
        T p.2.2.1 = Complex.I • p.2.2.1 ∧
        T p.2.2.2 = (-Complex.I) • p.2.2.2 ∧
        R p.1 = p.1 ∧ R p.2.1 = p.2.1 ∧
        R p.2.2.1 = -p.2.2.1 ∧ R p.2.2.2 = -p.2.2.2) := by
  sorry

end OMA.S_mo_321900
