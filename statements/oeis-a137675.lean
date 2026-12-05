import Mathlib

/-!
# OEIS A137675: primes `p` with four symmetric prime pairs `p ± a, p ± b, p ± c, p ± d`

Source: https://oeis.org/A137675
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the prime numbers `p` such that `p ± a`, `p ± b`, `p ± c` and `p ± d` are prime
numbers, where `a, b, c, d` are distinct positive integers with `p > d > c > b > a` (offset 1:
`37, 41, 43, 47, 53, 59, 67, 71, …`). The entry states the conjecture (R. Israel, 2026): the
sequence includes all primes `> 61`.

Conventions:
* `p - a` etc. are natural-number differences; since `a, b, c, d < p` they do not truncate.
-/

namespace OMA.S_oeis_a137675

/-- `p ± x` are both prime. -/
def SymPrime (p x : ℕ) : Prop :=
  (p - x).Prime ∧ (p + x).Prime

/-- The conjecture stated in the entry: every prime `p > 61` has `0 < a < b < c < d < p` with
`p ± a, p ± b, p ± c, p ± d` all prime. -/
theorem main : ∀ p : ℕ, p.Prime → 61 < p → ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < p ∧
    SymPrime p a ∧ SymPrime p b ∧ SymPrime p c ∧ SymPrime p d := by
  sorry

end OMA.S_oeis_a137675
