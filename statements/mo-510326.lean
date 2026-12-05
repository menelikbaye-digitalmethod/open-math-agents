import Mathlib

/-!
# A variant of Romanoff's question

Source: https://mathoverflow.net/questions/510326
Credit: @jarrettbranch

Not every large odd integer is `2^k + p` with `p` prime (local obstructions). The question: *is it
possible that numbers of the form 2^k + m, with Ω(m) < ln ln m, represent all large odd numbers?*
(`Ω` is the number of prime factors counted with multiplicity.)

Conventions:
* `k, m` are natural numbers. `m ≥ 3` is required so that `ln ln m > 0`; for `m ≤ 2` the condition
  `Ω(m) < ln ln m` fails or is meaningless anyway.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_510326

/-- The question of mo-510326, in the affirmative: every sufficiently large odd `n` is `2^k + m`
with `Ω(m) < ln ln m`. -/
theorem main : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → Odd n → ∃ k m : ℕ, 3 ≤ m ∧ n = 2 ^ k + m ∧
    (m.primeFactorsList.length : ℝ) < Real.log (Real.log m) := by
  sorry

end OMA.S_mo_510326
