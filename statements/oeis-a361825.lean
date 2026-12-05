import Mathlib

/-!
# OEIS A361825: least unused multiple of the least prime not dividing the sum of the two previous terms

Source: https://oeis.org/A361825
Credit: Sudharsan Rajendiran

A361825: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not yet
appeared that is a multiple of the smallest prime that does not divide a(n-2) + a(n-1).
The OEIS entry conjectures that the sequence is a permutation of the positive integers.

Conventions: `terms k` is the list of the first `k + 2` terms, newest first
(`terms 0 = [2, 1]`). `next l` is the least positive `m` not in `l` that is divisible by the least
prime `p` not dividing the sum of the two newest entries of `l` (such `p` and `m` always exist,
so the `sInf` are attained). `a n` (offset 1) reads the `n`-th term; the value `a 0` is junk and
is excluded from the statement, which says `a` is a bijection from `{n | 1 ≤ n}` onto `{m | 1 ≤ m}`.
-/

namespace OMA.S_oeis_a361825

/-- The least prime not dividing `s`. -/
noncomputable def leastNonDivPrime (s : ℕ) : ℕ := sInf {p | p.Prime ∧ ¬ p ∣ s}

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧ leastNonDivPrime (l.getD 0 0 + l.getD 1 0) ∣ m}

/-- The first `k + 2` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A361825(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a361825
