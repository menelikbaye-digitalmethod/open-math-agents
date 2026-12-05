import Mathlib

/-!
# OEIS A097324: numbers n such that A067655(n) is different from A049606(n)

Source: https://oeis.org/A097324
Credit: Sudharsan Rajendiran

A067655(n) is the denominator of the coefficient of `x^n` in `exp(2x/(1-x))` and A049606(n) is the
largest odd divisor of `n!`. A097324 lists the `n` with A067655(n) ≠ A049606(n)
(14, 18, 23, 25, 29, 35, 36, 40, ...). As the entry notes, equivalently, the denominator of
`2^n/n!` differs from the denominator of `Sum_{k=1..n} C(n-1,k-1) * 2^k/k!` (the latter sum is the
coefficient of `x^n` in `exp(2x/(1-x))`, and the denominator of `2^n/n!` is the largest odd divisor
of `n!` since the 2-adic valuation of `n!` is less than `n`). The entry conjectures that the
sequence is infinite, that the sequence and its complement equipartition `ℕ`, and that the
difference between consecutive members never exceeds 7. We state all three, as a conjunction.

Conventions: we use the equivalent characterization above, for `n ≥ 1` (offset 1), with
denominators of rationals in lowest terms (`Rat.den`). Equipartition is stated as: the proportion
of members among `1, ..., N` tends to `1/2`. The gap claim is stated as: every member `n` is
followed by another member `m` with `n < m ≤ n + 7`.
-/

namespace OMA.S_oeis_a097324

/-- `n ≥ 1` is in A097324: the denominator of `Sum_{k=1..n} C(n-1,k-1) 2^k/k!` differs from the
denominator of `2^n/n!`. -/
abbrev InSeq (n : ℕ) : Prop :=
  1 ≤ n ∧ (∑ k ∈ Finset.Icc 1 n, ((Nat.choose (n - 1) (k - 1) : ℚ) * 2 ^ k / (Nat.factorial k : ℚ))).den ≠
    ((2 : ℚ) ^ n / (Nat.factorial n : ℚ)).den

theorem main :
    Set.Infinite {n : ℕ | InSeq n} ∧
    Filter.Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter InSeq).card : ℝ) / N)
      Filter.atTop (nhds (1 / 2)) ∧
    (∀ n : ℕ, InSeq n → ∃ m : ℕ, n < m ∧ m ≤ n + 7 ∧ InSeq m) := by
  sorry

end OMA.S_oeis_a097324
