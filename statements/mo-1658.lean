import Mathlib

/-!
# Composition of one-variable signomial series

MathOverflow question 1658, Properties of signomial Functions in one variable.
https://mathoverflow.net/questions/1658

The closure question is interpreted for real signomial series converging on the
positive real axis. A composition on that whole axis requires the inner function
to take values in the domain of the outer function.
-/

namespace OMA.S_mo_1658

def IsSignomial (f : ℝ → ℝ) : Prop :=
  ∃ a p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧
    ∀ x : ℝ, 0 < x → HasSum (fun n => a n * x ^ p n) (f x)

theorem main :
    ∀ f g : ℝ → ℝ, IsSignomial f → IsSignomial g →
      ∃ h : ℝ → ℝ, IsSignomial h ∧
        ∀ x : ℝ, 0 < x → 0 < g x ∧ h x = f (g x) := by
  sorry

end OMA.S_mo_1658
