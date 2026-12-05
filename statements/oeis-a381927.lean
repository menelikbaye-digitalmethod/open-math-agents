import Mathlib

/-!
# OEIS A381927: Least k with at least n divisors d such that tau(k) = sigma(d) -- infinitude

Source: https://oeis.org/A381927
Credit: Sudharsan Rajendiran

A381927(n) (offset 1, Felix Huber, Mar 2025) is the least positive integer `k` which has at least
`n` divisors `d` for which `tau(k) = sigma(d)` (data: 1, 132, 33660, 658812, 14982660, ...). The
entry conjectures that this sequence is infinite, i.e. that `a(n)` exists for every `n ≥ 1`.

Conventions: `tau k = k.divisors.card`, `sigma d = ∑ e ∈ d.divisors, e`. The sequence is infinite
iff for every `n` some positive `k` has at least `n` such divisors; we state that. (The entry's
second, conditional conjecture is not stated.)
-/

namespace OMA.S_oeis_a381927

/-- The number of divisors `d` of `k` with `sigma(d) = tau(k)`. -/
def cnt (k : ℕ) : ℕ :=
  (k.divisors.filter fun d => ∑ e ∈ d.divisors, e = k.divisors.card).card

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ n ≤ cnt k := by
  sorry

end OMA.S_oeis_a381927
