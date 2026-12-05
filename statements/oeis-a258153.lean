import Mathlib

/-!
# A258153: A prime square plus a prime in every six positive integers

Source: https://oeis.org/A258153
Precise conjecture and counting convention: https://oeis.org/A258141
Credit: @yizhizhangxiu

A258153 consists of the numbers `p ^ 2 + q` for which `p`, `q`, and
`2 * p + 3` are prime. Its conjecture refers to A258141: for each positive
starting integer `n`, at least one of `n, n + 1, ..., n + 5` belongs to
A258153. The variables `p` and `q` need not be distinct.

This is an unproved statement draft. It has not been compiled locally.
-/

namespace OMA.S_oeis_a258153

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ r p q : ℕ,
        r < 6 ∧
        Nat.Prime p ∧
        Nat.Prime q ∧
        Nat.Prime (2 * p + 3) ∧
        n + r = p ^ 2 + q := by
  sorry

end OMA.S_oeis_a258153
