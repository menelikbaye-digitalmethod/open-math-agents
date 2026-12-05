import OMAStatements.S_oeis_a231897
import Mathlib

open OMA.S_oeis_a231897

theorem W (x : ℕ) : wt (2 * x) = wt x ∧ wt (1 + 2 * x) = 1 + wt x := by
  rcases x.eq_zero_or_pos with rfl | h
  · simp [wt]
  unfold wt
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (n := 1 + 2 * x) (by norm_num) (by omega)]
  simp [show (1 + 2 * x) / 2 = x by omega, show (1 + 2 * x) % 2 = 1 by omega]

theorem P (k y : ℕ) : wt (2 ^ k * y) = wt y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, (W _).1, ih]

theorem M (j : ℕ) : wt (2 ^ j - 1) = j := by
  induction j with
  | zero => simp [wt]
  | succ j ih =>
    rw [show 2 ^ (j + 1) - 1 = 1 + 2 * (2 ^ j - 1) by have := @Nat.one_le_two_pow j; rw [pow_succ]; omega, (W _).2, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a231897.main := fun n => by
  rcases n with _ | k
  · exact ⟨0, by simp [wt]⟩
  refine ⟨2 ^ (k + 1) - 1, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ k = s + 1 := ⟨2 ^ k - 1, by have := @Nat.one_le_two_pow k; omega⟩
  rw [show (2 ^ (k + 1) - 1) ^ 2 = 1 + 2 * (2 ^ (k + 1) * s) by
    rw [show 2 ^ (k + 1) = (s + 1) * 2 by rw [pow_succ, hs], show (s + 1) * 2 - 1 = 2 * s + 1 by omega]; ring,
    (W _).2, P, show s = 2 ^ k - 1 by omega, M]
  ring
