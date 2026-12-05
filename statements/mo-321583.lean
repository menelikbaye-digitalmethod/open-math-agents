import Mathlib
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-! Source: https://mathoverflow.net/questions/321583 -/


namespace OMA.S_mo_321583

/-- For q > 1 the series is a divisor-sum power series in 1/q. For
0 < q < 1, its partial sums split into power sums and a convergent
remainder given by the same divisor-sum power series in q. -/
theorem main : ∀ (a : ℕ) (q : ℝ),
    (1 < q →
      Summable (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) ∧
      (∑' n : ℕ+, (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) =
        -(∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * q⁻¹ ^ (n : ℕ))) ∧
    (0 < q → q < 1 →
      ¬ Summable (fun n : ℕ+ => (n : ℝ) ^ a / (1 - q ^ (n : ℕ))) ∧
      (∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a / (1 - q ^ n)) =
        (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ a * q ^ n / (1 - q ^ n))) ∧
      Summable (fun n : ℕ+ => (n : ℝ) ^ a * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) ∧
      (∑' n : ℕ+, (n : ℝ) ^ a * q ^ (n : ℕ) / (1 - q ^ (n : ℕ))) =
        ∑' n : ℕ+, (ArithmeticFunction.sigma a n : ℝ) * q ^ (n : ℕ)) := by sorry

end OMA.S_mo_321583
