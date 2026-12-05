import Mathlib

/-!
# A213904: the least pair of prime quadruples `p, p+2, p+6, p+8` whose first members differ
by `30*n`, with no other prime quadruple between the pair

Source: https://oeis.org/A213904
Credit: @trnorga

The terms of A213904 are `a n = 0` when no such pair exists, and otherwise the first member `p`
of the least pair of prime quadruples `(p, p+2, p+6, p+8)` and `(p + 30*n, ..., p + 30*n + 8)`
with no other prime quadruple starting strictly between them. Data (offset 1):

  n : 1      2  3   4       5  6       7     8       9  10      11    12 13   14       ...
  a : 1006301 0 11 1022381  0 3512051 1871 632081   0 1121831 15731  0 1481 1155611 ...

The entry records that for `n` congruent to 2 or 5 mod 7 no solution exists at all, one of the
eight numbers being divisible by 7 (comment by Jud McCranie, Jun 17 2013), and words its
conjecture as:

  a(n) is 0 if no such pair of prime quadruples is conjectured to exist for the indicated
  difference.

So the conjecture is that this divisibility obstruction is the only one: for every `n >= 1` with
`n mod 7` different from `2` and from `5` a pair of prime quadruples at distance exactly `30*n`
exists, i.e. `a n > 0`.

Two readings of `a` are visible in the data and agree: the least `p` with `p` and `p + 30*n`
both starting a quadruple, and the least such `p` with no quadruple starting in between. They
differ for `n = 6` (the pair `11, 191` has difference `180 = 30*6`, but `101` starts a quadruple
between them, and the entry's `a(6) = 3512051`), so the statement below asks for the faithful
adjacent pair, which is exactly the assertion `a n != 0`.

Conventions: `IsQuad p` says that `p`, `p+2`, `p+6`, `p+8` are all prime; `n` ranges over `ℕ`
with `n >= 1` (the offset of the sequence is 1). This file only states the conjecture; nothing
is proved here.
-/

namespace OMA.S_oeis_a213904

/-- `p` starts a prime quadruple: `p`, `p + 2`, `p + 6` and `p + 8` are all prime. -/
def IsQuad (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/-- Conjecture (OEIS A213904): for `n >= 1` with `n` not congruent to `2` or `5` mod 7, some
prime quadruple starts at `p` and another one starts at `p + 30 * n`, with no prime quadruple
starting strictly between the two. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n % 7 ≠ 2 → n % 7 ≠ 5 →
    ∃ p : ℕ, IsQuad p ∧ IsQuad (p + 30 * n) ∧
      ∀ q : ℕ, p < q → q < p + 30 * n → ¬ IsQuad q := by
  sorry

end OMA.S_oeis_a213904
