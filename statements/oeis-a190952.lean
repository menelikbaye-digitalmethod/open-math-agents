import Mathlib

/-!
# A190952: Irwin's count of the terms up to n

Source: https://oeis.org/A190952
Credit: @ivillar

Status: open conjecture (Benedict W. J. Irwin, Jun 15 2016).

A190952 (offset 3): largest integer k for which exp(k) < k^n, n >= 3;
data 4, 8, 12, 16, 21, 26, 30, 35, 40, 45, 51, 56, ...

Conjecture (Benedict W. J. Irwin, Jun 15 2016): there are floor((n+1)/log(n+1)) - 2 terms less than or
equal to n.

Formalization notes:
* `a n` is the supremum of the natural numbers k with exp(k) < k^n. For n >= 3 the largest integer with
  this property is positive (exp(2) < 2^3 <= 2^n), so taking k natural does not change the value.
* The terms of the sequence are a(m) for m >= 3, so the number of terms less than or equal to n is the
  cardinality of {m | 3 <= m and a(m) <= n}.
* log is the natural logarithm and floor is `Int.floor`; the conjecture is stated for every n >= 1
  (for n = 0 the expression (n+1)/log(n+1) involves log 1 = 0).
* The second conjecture in the entry, a generating function of the sequence, is not treated here.
-/

namespace OMA.S_oeis_a190952

/-- A190952: the largest natural number `k` with `exp k < k ^ n` (meaningful for `n ≥ 3`). -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Real.exp k < (k : ℝ) ^ n}

/-- Irwin's conjecture: exactly `⌊(n+1)/log(n+1)⌋ - 2` terms of A190952 are at most `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ({m : ℕ | 3 ≤ m ∧ a m ≤ n}.ncard : ℤ) =
      ⌊((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)⌋ - 2 := by
  sorry

end OMA.S_oeis_a190952
