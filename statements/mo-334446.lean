import Mathlib

/-!
# Enforcing monotonicity in a functional equation
Source: https://mathoverflow.net/questions/334446

For a continuous outer function, a global nondecreasing solution
exists exactly when every finite set of sample points admits an
ordered selection from its inverse fibers. This allows the endpoint
constraints and the ordering inequalities to be imposed together,
even when the outer function has several inverse branches.
-/

namespace OMA.S_mo_334446

theorem main : ∀ (f₁ f₂ : unitInterval → ℝ), Continuous f₂ →
    ((∃ g : unitInterval → unitInterval,
      g 0 = 0 ∧ g 1 = 1 ∧ Monotone g ∧ ∀ x, f₂ (g x) = f₁ x) ↔
    (∀ S : Finset unitInterval, ∃ g : unitInterval → unitInterval,
      g 0 = 0 ∧ g 1 = 1 ∧ MonotoneOn g (S : Set unitInterval) ∧
        ∀ x ∈ S, f₂ (g x) = f₁ x)) := by
  sorry

end OMA.S_mo_334446
