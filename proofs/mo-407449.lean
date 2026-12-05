import OMAStatements.S_mo_407449
import Mathlib
open Finset

/-! Cauchy–Schwarz on each row (entries are 0 or 1), then swap the sums: the weight of `x j ^ 2`
is `∑ k ∑ i, A i k * A i j`, at most `n` for `k = j` and at most `1` for each `k ≠ j`. -/

theorem OMA.solution : type_of% @OMA.S_mo_407449.main := by
  intro n A binary _ overlap x
  have e (i j) : A i j * A i j = A i j := by rcases binary i j with h|h <;> simp [h]
  have coeff (j : Fin n) : ∑ i, (∑ k, A i k) * A i j ≤ 2 * (n : ℝ) - 1 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    calc _ ≤ ∑ k : Fin n, ((if k = j then (n : ℝ) - 1 else 0) + 1) := sum_le_sum fun k _ => by
          by_cases h : k = j
          · subst h
            simpa [e] using sum_le_card_nsmul univ _ 1 fun i _ =>
              (by rcases binary i k with h|h <;> simp [h] : A i k ≤ 1)
          · simpa [h] using overlap k j h
      _ = _ := by simp [sum_add_distrib]; ring
  calc _ ≤ ∑ i, (∑ k, A i k) * ∑ j, A i j * x j ^ 2 := sum_le_sum fun i _ => by
        simpa only [← mul_assoc, mul_pow, sq (A _ _), e] using
          sum_mul_sq_le_sq_mul_sq univ (A i) (fun j => A i j * x j)
    _ = ∑ j, (∑ i, (∑ k, A i k) * A i j) * x j ^ 2 := by
      simp_rw [mul_sum, sum_mul, ← mul_assoc]
      exact sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (coeff j) (sq_nonneg _)
