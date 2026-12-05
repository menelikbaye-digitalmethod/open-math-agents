import Mathlib

/-!
# OEIS A279035: column digit sums of zero-padded powers of 2

Source: https://oeis.org/A279035

Credit: @max-otc

Row k (k ≥ 1) of the array is 2^(k-1) left-padded with zeros to k digits. a(n) is the sum of the digits in column n (counted from the left), with offset 1.
The digit of row k in column n is the decimal digit of 2^(k-1) at position k-n from the right, and it is nonzero only for n ≤ k < 2n+1, so the sum is finite.
The claim is the limit a(n)/n → (9/2)*log_5(2) ≈ 1.93804 (Schoenfield's conjecture), which is the precise form of 'a(n) ~ c*n with c ≈ 1.93'.
Not stated here: the approximate statement 'c ≈ 1.93' is implied by the exact limit and is not stated separately.
-/

namespace OMA.S_oeis_a279035

/-- Column digit sum: sum over rows k from n to 2n of the digit of 2^(k-1) at place 10^(k-n). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Ico n (2 * n + 1), (2 ^ (k - 1) / 10 ^ (k - n)) % 10

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop
    (nhds (9 / 2 * Real.logb 5 2)) := by
  sorry

end OMA.S_oeis_a279035
