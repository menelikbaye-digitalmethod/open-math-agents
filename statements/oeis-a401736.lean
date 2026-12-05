import Mathlib

/-!
# Unbounded diagonal of the greedy square coloring

Source: https://oeis.org/A401736
Conjecture: Alper Ferudun

Each of the finitely many permissible side lengths forbids at most
one color, so the infimum chooses the least permitted natural number.
-/

namespace OMA.S_oeis_a401736

open Function
open scoped Classical

noncomputable def color (x y : ℕ) : ℕ :=
  sInf {c : ℕ | ∀ d : ℕ, ∀ _hd : 0 < d ∧ d ≤ x ∧ d ≤ y,
    ¬ (color (x - d) y = c ∧ color x (y - d) = c ∧ color (x - d) (y - d) = c)}
termination_by x + y
decreasing_by all_goals omega

theorem main : ∀ c : ℕ, ∃ n : ℕ, c < color n n := by
  sorry

end OMA.S_oeis_a401736
