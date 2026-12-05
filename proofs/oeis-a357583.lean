import OMAStatements.S_oeis_a357583
import Mathlib

open OMA.S_oeis_a357583 Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a357583.main := by
  have G : ∀ (S : Type) [CommSemiring S] (w : ℕ → S) (m : ℕ), rowPolynomial w (m + 1) = X * recursion w m 0 := by
    intro S _ w
    have Z : ∀ k n, n < k → convolution w k n = 0 := by
      intro k; induction k with
      | zero => omega
      | succ k ih => intro n hn; exact sum_eq_zero fun i hi => by rw [ih i (by simp at hi; omega), zero_mul]
    have F : ∀ m p, recursion w m p = ∑ k ∈ range (m + 1), C (∑ i ∈ range (m + 1), convolution w k i * w (m + p + 1 - i)) * X ^ k := by
      intro m; induction m with
      | zero => intro p; simp [recursion, S_oeis_a357583.convolution]
      | succ m ih =>
        intro p
        rw [recursion, ih (p + 1), ih 0]
        have hA : ∀ k, ∑ i ∈ range (m + 1 + 1), convolution w k i * w (m + 1 + p + 1 - i) =
            (∑ i ∈ range (m + 1), convolution w k i * w (m + (p + 1) + 1 - i)) + convolution w k (m + 1) * w (p + 1) := fun k => by
          rw [show m + 1 + p + 1 = m + (p + 1) + 1 by omega, sum_range_succ, show m + (p + 1) + 1 - (m + 1) = p + 1 by omega]
        simp only [hA, ← convolution.eq_2, map_add, add_mul, sum_add_distrib, Nat.add_zero]
        congr 1
        · rw [sum_range_succ _ (m + 1), sum_eq_zero (s := range (m + 1)) (f := fun i => convolution w (m + 1) i * w (m + (p + 1) + 1 - i)) fun i hi => by simp [Z _ _ (mem_range.1 hi)]]
          simp
        · rw [sum_range_succ' _ (m + 1)]
          simp [mul_sum, sum_mul, S_oeis_a357583.convolution]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    intro m
    rw [rowPolynomial, F, sum_range_succ']
    simp [S_oeis_a357583.convolution, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact ⟨G ℕ givenWeight, G⟩
