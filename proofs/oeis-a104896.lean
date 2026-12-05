import OMAStatements.S_oeis_a104896
import Mathlib

namespace OMA.P104896

open OMA.S_oeis_a104896

abbrev Q (m : ℕ) : Prop := 0 < m ∧ ∀ d ∈ Nat.digits 10 m, d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2

def c (M : ℕ) : ℕ := ∑ m ∈ Finset.range M, if Q m then 1 else 0

lemma key (N r : ℕ) (hr : r < 10) : Q (10 * N + r) ↔ 3 ≤ r ∧ (N = 0 ∨ Q N) := by
  by_cases h : r = 0 ∧ N = 0
  · simp [h]
  rw [add_comm, Q, Nat.digits_add 10 (by norm_num) r N hr (by omega)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; omega
  · simp [hN, hN.ne', show ¬r = 0 ∧ ¬r = 1 ∧ ¬r = 2 ↔ 3 ≤ r by omega, -Nat.digits_of_two_le_of_pos]

lemma blk (N : ℕ) :
    ∑ x ∈ Finset.range 10, (if Q (10 * N + x) then 1 else 0) = if N = 0 ∨ Q N then 7 else 0 := by
  rw [Finset.sum_congr rfl fun x hx => if_congr (key N x (Finset.mem_range.1 hx)) rfl rfl]
  by_cases h : N = 0 ∨ Q N <;> simp only [h, and_true, and_false] <;> decide

lemma step (M : ℕ) : c (10 * M) = 7 * c M + 7 * min M 1 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    have := Finset.sum_range_add (fun x => if Q x then 1 else 0) (10 * M) 10
    rw [← mul_add_one, ← c, ← c, ih, blk] at this
    rw [this, c, c, Finset.sum_range_succ]
    rcases M with _ | M <;> simp <;> split_ifs <;> omega

end OMA.P104896

open OMA.P104896 OMA.S_oeis_a104896 in
theorem OMA.solution : type_of% @OMA.S_oeis_a104896.main := by
  intro n
  rw [Finset.card_filter]
  change a n = c (10 ^ n)
  induction n with
  | zero => rfl
  | succ n ih => rw [a, ih, pow_succ', step, min_eq_right (Nat.one_le_pow _ _ (by norm_num : 0 < 10))]
