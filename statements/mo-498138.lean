import Mathlib

/-!
# The quantified arithmetic form of Landau's problem

Source: https://mathoverflow.net/questions/498138
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The formula using only arithmetic and inequality is equivalent to
the assertion that primes of the form n^2 + 1 occur for unbounded n.
-/

namespace OMA.S_mo_498138

theorem main :
    (∀ x : ℕ, ∃ y : ℕ, ∀ u v : ℕ, (x+y)*(x+y)+1 ≠ (u+2)*(v+2)) ↔
      (∀ x : ℕ, ∃ n : ℕ, x ≤ n ∧ (n*n+1).Prime) := by
  sorry

end OMA.S_mo_498138