import Mathlib

/-!
# Conjecture relating differential equation and sum of a function over partitions

Source: https://mathoverflow.net/questions/163235
Partition statistic: https://mathoverflow.net/questions/132338
Credit: @sjortiz
-/

namespace OMA.S_mo_163235

open scoped BigOperators

/-- The statistic on the row lengths of a partition, in decreasing order.
The number of boxes is sufficient recursion fuel since each branch deletes at least one box. -/
def partitionStatistic : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, rows =>
    match rows.zipIdx.argmax (fun (width, index) => width + index) with
    | none => 1
    | some (width, index) =>
      let row := index + 1
      (row + width).choose row * partitionStatistic fuel (rows.drop row) *
        partitionStatistic fuel ((rows.map (· - width)).filter (· ≠ 0))

/-- The partition sum equals the specified coefficient of the exponential generating series.
Rescaling by `Polynomial.X` substitutes `q * x` for `x`. The factorial converts the
ordinary formal power series coefficient into the exponential coefficient `c_(n+1)`. -/
theorem main : ∀ g : PowerSeries (Polynomial ℚ),
    PowerSeries.constantCoeff g = 1 →
    PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g →
    ∀ n : ℕ, 0 < n →
    (PowerSeries.coeff (n + 1) g).coeff ((n - 1) * n / 2) * (Nat.factorial (n + 1) : ℚ) =
      ∑ p : Nat.Partition n, (partitionStatistic n (p.parts.sort (· ≥ ·)) : ℚ) := by
  sorry

end OMA.S_mo_163235
