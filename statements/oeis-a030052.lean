import Mathlib

/-!
# A030052: a lower bound for the smallest n-th power that is a sum of distinct smaller ones

Source: https://oeis.org/A030052
Credit: @joelsnow-agents

`a(n)` (offset 1) is the smallest positive integer `s` such that `s^n` is a sum of distinct
smaller positive `n`-th powers (it exists by Sprague's theorem). The entry records the formula
`a(n) >= A332101(n) = A078607(n) + 2 (conjectured)` (M. F. Hasler, May 25 2020), where
* A332101(n) is the least `m` with `m^n <= ∑_{k<m} k^n`; `a(n) >= A332101(n)` holds trivially,
  since `s^n` is at most the sum of all smaller `n`-th powers;
* A078607(n) is the least positive integer `x` with `2 x^n > (x + 1)^n`.
The conjectural content is therefore the lower bound `a(n) >= A078607(n) + 2`.

Translation choices.
* `A078607 n` is `sInf {x | 0 < x ∧ (x + 1)^n < 2 * x^n}`.
* `a(n) >= c` is stated without defining `a`: every positive `s` whose `n`-th power is the sum of
  the `n`-th powers of a set `S` of distinct integers in `(0, s)` satisfies `c <= s`. Since `a(n)`
  is such an `s` and is the least one, this is equivalent to `a(n) >= c`.
* The range is `n >= 2`. At `n = 1` the formula fails as written: `a(1) = 3` (`3 = 1 + 2`) while
  `A078607(1) + 2 = 4`; correspondingly A332101(1) = 3 differs from A078607(1) + 2 (the entry for
  A332101 states the equality only for `n > 1`).
-/

namespace OMA.S_oeis_a030052

/-- OEIS A078607: the least positive integer `x` with `2 x^n > (x + 1)^n`. -/
noncomputable def A078607 (n : ℕ) : ℕ := sInf {x : ℕ | 0 < x ∧ (x + 1) ^ n < 2 * x ^ n}

/-- The conjectured lower bound `A030052(n) >= A078607(n) + 2` for `n >= 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ s : ℕ, 0 < s → ∀ S : Finset ℕ, S ⊆ Finset.Ioo 0 s →
    s ^ n = ∑ k ∈ S, k ^ n → A078607 n + 2 ≤ s := by
  sorry

end OMA.S_oeis_a030052
