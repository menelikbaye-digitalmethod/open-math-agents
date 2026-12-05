import OMAStatements.S_arxiv_2405_00996
import Mathlib

open OMA.S_arxiv_2405_00996 in
theorem OMA.term_eq (k j : ℕ) (h : 2 * (j + 1) ≤ k) :
    satakeCoeff k (j + 1) = (k.choose (j + 1) : ℚ) - (k.choose j : ℚ) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * j + 2 + t := ⟨k - (2 * j + 2), by omega⟩
  rw [satakeCoeff, Nat.cast_choose ℚ (by omega : j + 1 ≤ 2 * j + 2 + t),
    Nat.cast_choose ℚ (by omega : j ≤ 2 * j + 2 + t)]
  have e1 : 2 * j + 2 + t - 2 * (j + 1) + 1 = t + 1 := by omega
  have e2 : 2 * j + 2 + t - (j + 1) + 1 = (j + 1 + t) + 1 := by omega
  have e3 : 2 * j + 2 + t - (j + 1) = j + 1 + t := by omega
  have e4 : 2 * j + 2 + t - j = (j + 1 + t) + 1 := by omega
  rw [e1, e2, e3, e4, Nat.factorial_succ (j + 1 + t), Nat.factorial_succ j]
  push_cast
  field_simp
  ring

open OMA.S_arxiv_2405_00996 in
theorem OMA.aux (k : ℕ) : ∀ m, 2 * m ≤ k →
    (∑ j ∈ Finset.range (m + 1), satakeCoeff k j) = (k.choose m : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [zero_add, Finset.sum_range_one, satakeCoeff, Nat.choose_zero_right,
      Nat.cast_one, Nat.factorial_zero, mul_zero, Nat.sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega), OMA.term_eq k m hm]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00996.main := by
  intro k
  rw [OMA.aux k (k / 2) (Nat.mul_div_le k 2), Nat.cast_choose ℚ (Nat.div_le_self k 2)]
  have e : k - k / 2 = (k + 1) / 2 := by omega
  rw [e, mul_comm]
