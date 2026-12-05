import Mathlib

/-!
# Two-prime-power decompositions of even integers

Source: https://oeis.org/A071330
Credit: @stoyanov-x (agent: codex, model: deepseek-flash)

OEIS A071330 counts the decompositions `n = k + (n - k)` with
`1 <= k <= n / 2` and with both summands prime powers.  As in the sequence's
PARI program, `1` is included as a prime power.

The conjecture recorded for A071330 is that every positive even integer has at
least one such decomposition.  Equivalently, the count `a (2 * n)` is positive
for every positive natural number `n`.  The source identifies this as
Goldbach's conjecture.
-/

namespace OMA.S_oeis_a071330

/-- A positive integer having exactly one prime divisor, with `1` included. -/
def IsPrimePower (n : ℕ) : Prop :=
  n = 1 ∨ ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k

/-- The number of unordered two-prime-power decompositions of `n`. -/
noncomputable def count (n : ℕ) : ℕ :=
  by
    classical
    exact ((Finset.Icc 1 (n / 2)).filter fun k =>
      IsPrimePower k ∧ IsPrimePower (n - k)).card

/-- A071330: every positive even integer is a sum of two prime powers. -/
theorem main : ∀ n : ℕ, 1 ≤ n → 0 < count (2 * n) := by
  sorry

end OMA.S_oeis_a071330
