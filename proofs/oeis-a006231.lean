import OMAStatements.S_oeis_a006231
import Mathlib

open OMA.S_oeis_a006231 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a006231.main := by
  have A (n N : ℕ) (h : n + 2 ≤ N) : (a n : ℚ) = ∑ k ∈ range N, (n.descFactorial k : ℚ) / k - n := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega), a, Nat.cast_sum, sum_congr rfl fun k hk => Nat.cast_div_charZero ((Nat.dvd_factorial (by simp at hk; omega)
      le_rfl).trans (Nat.factorial_dvd_descFactorial n k)), sum_subset (s₂ := Ico 2 N) (fun k hk => by simp at hk ⊢; omega)
      fun k hk hk' => by simp at hk hk'; simp [Nat.descFactorial_of_lt (hk' hk.1)]]
    simp
  have D (j : ℕ) : (a (j + 1) : ℚ) - a j = ∑ i ∈ range (j + 2), (j.descFactorial i : ℚ) - 1 := by
    rw [A _ (j + 3) (by omega), A j (j + 3) (by omega), sum_range_succ' _ (j + 2), sum_range_succ' _ (j + 2)]
    rw [← sum_congr rfl fun i (hi : i ∈ range (j + 2)) => (show ((j + 1).descFactorial (i + 1) : ℚ) / ↑(i + 1) -
      (j.descFactorial (i + 1) : ℚ) / ↑(i + 1) = j.descFactorial i by
        rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
        rcases le_or_gt i j with h | h
        · push_cast [h]; field_simp; ring
        · simp [Nat.descFactorial_of_lt h]), sum_sub_distrib]
    push_cast
    ring
  have R (j : ℕ) : (a (j + 2) : ℤ) - (j + 2) * a (j + 1) + (j + 1) * a j - (j + 1) = 0 := by
    have Es : ∑ i ∈ range (j + 3), ((j + 1).descFactorial i : ℚ) = (j + 1) * ∑ i ∈ range (j + 2), (j.descFactorial i : ℚ) + 1 := by
      rw [sum_range_succ', mul_sum]; simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero]; push_cast; ring
    qify
    linear_combination D (j + 1) - (j + 1 : ℚ) * D j + Es
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h3 := R (j + 3); have h2 := R (j + 2); have h1 := R (j + 1)
  simp
  push_cast at *
  linear_combination h3 - 2 * h2 + h1
