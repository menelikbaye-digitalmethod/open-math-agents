import Mathlib

/-!
# A339579: least nonnegative integer `k` such that `n*2^k - 1` is composite

Source: https://oeis.org/A339579
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A339579(n) (offset 1) is the least nonnegative integer `k` such that `n*2^k - 1` is composite:
4, 3, 5, 2, 0, 4, 0, 1, 0, 0, 0, 3, ... For instance `a(1) = 4`: the numbers `2^k - 1` for
`k = 0, 1, 2, 3` are 0, 1, 3, 7 (not composite) and `2^4 - 1 = 15` is composite.

Conjecture (OEIS comment): the sequence is conjectured to grow without limit, that is, it is
unbounded.

Formalization notes:
* A number `m` is composite when `m > 1` and `m` is not prime; so 0 and 1 are not composite,
  as the term `a(1) = 4` requires.
* `a n` is the least element of the set of admissible `k` (`sInf`). Unboundedness: for every
  bound `B` some `n >= 1` has `a(n) > B`. Since `n*2^(k+1) - 1 = 2*(n*2^k - 1) + 1`, this is
  a statement about arbitrarily long chains of primes `p, 2p+1, 4p+3, ...`.
-/

namespace OMA.S_oeis_a339579

/-- A339579(n): the least `k` such that `n * 2^k - 1` is composite. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 < n * 2 ^ k - 1 ∧ ¬ (n * 2 ^ k - 1).Prime}

/-- The sequence is unbounded. -/
theorem main : ∀ B : ℕ, ∃ n : ℕ, 0 < n ∧ B < a n := by
  sorry

end OMA.S_oeis_a339579
