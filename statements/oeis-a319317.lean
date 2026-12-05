import Mathlib

/-!
# A319317: numbers k such that A090616(k) > A054861(k)

Source: https://oeis.org/A319317
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A090616(k) is the exponent of the highest power of 4 dividing `k!` and A054861(k) is the
greatest `e` such that `3^e` divides `k!`. A319317 lists the `k` for which the first one is
larger: 8, 16, 17, 20, 24, 25, 26, 32, 34, 35, 40, 41, 44, 48, 49, 50, 52, 53, 64, 65, ...
(for instance `8! = 4^3 * 3^2 * 70`, so 8 is a term). Equivalently, these are the `k` for
which the highest power of 12 dividing `k!` is determined by the power of 3.

OEIS comment: both A054861 and A090616 are `k/2 + O(log k)`, nevertheless "it seems that the
number of k such that A090616(k) is bigger predominates. Conjecture: the ratio of k <= N such
that A090616(k) > A054861(k) tends to 1 as N tends to infinity, while the ratio of k <= N such
that A090616(k) < A054861(k) and A090616(k) = A054861(k) both tend to 0."

Formalization notes:
* `e4 k` and `e3 k` are the two exponents, written with `multiplicity` (`k!` is never zero,
  so both multiplicities are finite and are the usual exponents).
* The three ratios are taken over `1 <= k <= N`; the statement is the conjunction of the three
  limits in the comment.
-/

namespace OMA.S_oeis_a319317

/-- A090616(k): the exponent of the highest power of 4 dividing `k!`. -/
noncomputable def e4 (k : ℕ) : ℕ := multiplicity 4 (Nat.factorial k)

/-- A054861(k): the greatest `e` such that `3^e` divides `k!`. -/
noncomputable def e3 (k : ℕ) : ℕ := multiplicity 3 (Nat.factorial k)

/-- The proportion of `k ≤ N` with `e4 k > e3 k` tends to 1, and the proportions of `k ≤ N`
with `e4 k < e3 k` and with `e4 k = e3 k` both tend to 0. -/
theorem main :
    Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun k => e3 k < e4 k)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun k => e4 k < e3 k)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun k => e4 k = e3 k)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a319317
