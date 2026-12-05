import Mathlib

/-!
# A least-factor criterion for detecting almost primes

Source: https://mathoverflow.net/questions/36738
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For n at least two, the quotient by its least prime factor is one
or prime exactly when n has at most two prime factors counted with
multiplicity.
-/

namespace OMA.S_mo_36738

theorem main : ∀ (n : ℕ) (hn : 2 ≤ n),
    (n.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b) ↔
      (n/n.minFac = 1 ∨ (n/n.minFac).Prime) := by
  sorry

end OMA.S_mo_36738
