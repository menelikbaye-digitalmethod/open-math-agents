import Mathlib

/-!
# OEIS A354774: larger exponent in terms of A354169 that are sums of two powers of 2

Source: https://oeis.org/A354774
Reference: Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
The Binary Two-Up Sequence, arXiv:2209.04108 [math.CO], Sep 11 2022.

Let `a354169` denote OEIS A354169 (the binary two-up sequence): `a354169 n` is the smallest
nonnegative integer not equal to any earlier term `a354169 i` (`i < n`) whose binary
representation is disjoint from those of `a354169 i` for `⌈n/2⌉ ≤ i < n` (the previous
`⌊n/2⌋` terms, since `(n + 1) / 2 = n - n / 2`). This gives `0, 1, 2, 4, 8, 3, 16, 32, 64, 12, ...`.

OEIS A354774 (`a n` for `n ≥ 1`, offset 1) is the sequence of exponents of the larger power of 2
for the terms of `A354169` that are the sum of two distinct powers of `2`. The first terms for
`n = 1, 2, ...` are `1, 3, 4, 5, 6, 7, 9, 10, 4, 11, 13, 14, 6, 15, ...`.

Conjecture of N. J. A. Sloane (Jun 29 2022, proved in arXiv:2209.04108): for all `n ≥ 1`,
- (I) if `n = 3 * 2^(k - 1) - 3` (`k ≥ 2`), then `a n = (n + 1) / 2`, except
  `a 3 = a 9 = 4` and `a 21 = 5`;
- (II) if `n = 2^(k + 1) - 3` (`k ≥ 1`), then `a n = (n + 1) / 2`, except
  `a 5 = a 13 = 6` and `a 29 = 7`;
- (III) if `n = 3 * 2^(k - 1) - 2` (`k ≥ 2`), then `a n = n + 1`;
- (IV) if `n = 2^(k + 1) - 2` (`k ≥ 1`), then `a n = n + 1`;
- (V) otherwise `a n = n + 2`.
-/

namespace OMA.S_oeis_a354774

/-- OEIS A354169 (the binary two-up sequence): `a354169 n` is the smallest nonnegative integer not
already in `{a354169 i | i < n}` whose binary representation is bitwise disjoint from the previous
`⌊n/2⌋` terms `a354169 i` (`(n + 1) / 2 ≤ i < n`). -/
noncomputable def a354169 (n : ℕ) : ℕ :=
  sInf {m : ℕ | (∀ i < n, m ≠ a354169 i) ∧ ∀ i < n, (n + 1) / 2 ≤ i → m &&& a354169 i = 0}

/-- Predicate stating that `m` is the sum of two distinct powers of `2`. -/
noncomputable def isSumTwoPow2 (m : ℕ) : Prop :=
  ∃ i j : ℕ, i < j ∧ m = 2 ^ i + 2 ^ j

/-- OEIS A354774 (`n ≥ 1`): for the `n`-th term of `A354169` that is the sum of two distinct powers
of `2` (1-indexed via `Nat.nth ... (n - 1)`), the exponent of the larger power of `2` (`Nat.log 2`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.log 2 (a354169 (Nat.nth (fun k => isSumTwoPow2 (a354169 k)) (n - 1)))

/-- Sloane's explicit formula for `A354774(n)` (`n ≥ 1`): cases (I)-(V) together with the six small
exceptions `a(3) = a(9) = 4`, `a(21) = 5`, `a(5) = a(13) = 6`, `a(29) = 7`. -/
noncomputable def sloaneFormula (n : ℕ) : ℕ :=
  open Classical in
  if n = 3 ∨ n = 9 then 4
  else if n = 21 then 5
  else if n = 5 ∨ n = 13 then 6
  else if n = 29 then 7
  else if (∃ k : ℕ, 2 ≤ k ∧ n = 3 * 2 ^ (k - 1) - 3) ∨
          (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k + 1) - 3) then (n + 1) / 2
  else if (∃ k : ℕ, 2 ≤ k ∧ n = 3 * 2 ^ (k - 1) - 2) ∨
          (∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ (k + 1) - 2) then n + 1
  else n + 2

theorem main : ∀ n : ℕ, 1 ≤ n → a n = sloaneFormula n := by
  sorry

end OMA.S_oeis_a354774
