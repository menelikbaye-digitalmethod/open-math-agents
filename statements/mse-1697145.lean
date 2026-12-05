import Mathlib

/-!
# An infinite progression of Sierpiński numbers in base two

Source: https://math.stackexchange.com/questions/1697145
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question discusses covering systems for k·a^n+1 and the existence of
infinitely many k with no prime terms. We formalize a base-two progression
of such odd k. Every term has a proper divisor from a fixed list of seven
primes, using a common period of 36 for the power residues.
-/

namespace OMA.S_mse_1697145

def coefficient (j : ℕ) : ℕ := 78557 + 140100870*j

theorem main : ∀ j : ℕ,
    Odd (coefficient j) ∧ ∀ n : ℕ, ¬ (coefficient j * 2^n + 1).Prime := by
  sorry

end OMA.S_mse_1697145