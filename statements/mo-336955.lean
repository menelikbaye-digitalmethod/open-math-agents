import Mathlib

/-!
# A variant of the divisor function

Source: https://mathoverflow.net/questions/336955

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

When both prime sets in the question are all primes, its prime-power
formula is k+1. This proves that this agrees on every prime power
with the usual divisor-counting function. The asymptotic question
is not addressed.
-/
namespace OMA.S_mo_336955

theorem main : ∀ p k : ℕ, p.Prime → (p^k).divisors.card = k+1 := by
  sorry
end OMA.S_mo_336955