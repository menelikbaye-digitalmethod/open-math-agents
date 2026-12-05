import Mathlib

/-!
# A double sum of Jacobi symbols over odd squarefree integers

Source: https://mathoverflow.net/questions/438479
Credit: @MBMMurad

The question: "Let (m/n) be the Jacobi quadratic symbol defined for positive squarefree odd
integers n, m. Does the following sum go to infinity?
  ∑_{1 ≤ n ≤ (log x)^100} μ²(2n) ∑_{(log x)^100 < m ≤ x} (m/n) μ²(2m)/m,
where μ is the Möbius function." The one answer gives a square-root-cancellation heuristic and
guesses that the sum "can go to infinity on a subsequence"; it does not settle the question.

Formalization notes:
* `x` is real, `x → ∞`, and `log` is the natural logarithm. For integers, `n ≤ (log x)^100` and
  `(log x)^100 < m` mean `n ≤ ⌊(log x)^100⌋₊` and `⌊(log x)^100⌋₊ < m`, and `m ≤ x` means
  `m ≤ ⌊x⌋₊`.
* `μ²(2n)` is `1` when `n` is odd and squarefree and `0` otherwise, so both sums run over the odd
  squarefree integers, where the Jacobi symbol `(m/n)` is Mathlib's `jacobiSym m n`. The sum is
  stated as written, including the term `n = 1` (where `(m/1) = 1`).
* "Go to infinity" is read as tending to `+∞`; `main` is the affirmative answer.
-/

namespace OMA.S_mo_438479

/-- The double sum of the question at `x`. -/
noncomputable def S (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.log x ^ 100⌋₊,
    ((ArithmeticFunction.moebius (2 * n) : ℤ) : ℝ) ^ 2 *
      ∑ m ∈ Finset.Ioc ⌊Real.log x ^ 100⌋₊ ⌊x⌋₊,
        (jacobiSym (m : ℤ) n : ℝ) * ((ArithmeticFunction.moebius (2 * m) : ℤ) : ℝ) ^ 2 / m

/-- The double sum tends to `+∞` as `x → ∞`. -/
theorem main : Filter.Tendsto S Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_438479
