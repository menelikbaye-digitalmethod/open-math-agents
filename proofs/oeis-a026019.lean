import OMAStatements.S_oeis_a026019
import Mathlib.Tactic
-- R. J. Mathar's recurrence: each term is a rational factor times choose(3n,n).
open OMA.S_oeis_a026019 Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a026019.main := by
  have bf (n : ℕ) : ((3 * n).choose n : ℚ) = (3 * n)! / (n ! * (2 * n)!) := by
    rw [cast_choose ℚ (by omega : n ≤ 3 * n), show 3 * n - n = 2 * n by omega]
  have tf (n : ℕ) : a n = ((3 * n).choose n : ℚ) * (1 - n * (n - 1) * (n - 2) / ((2 * n + 1) * (2 * n + 2) * (2 * n + 3))) := by
    unfold a
    split_ifs with h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [cast_choose ℚ (by omega : k + 3 - 3 ≤ 3 * (k + 3)), show 3 * (k + 3) - (k + 3 - 3) = 2 * k + 9 by omega, bf, Nat.add_sub_cancel, show 2 * (k + 3) = 2 * k + 6 by omega]
      push_cast [factorial_succ]
      field_simp
      ring
    · interval_cases n <;> norm_num [Nat.choose]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, tf, tf, tf, bf, bf, bf]
  simp only [mul_add]
  push_cast [factorial_succ]
  field_simp
  ring
