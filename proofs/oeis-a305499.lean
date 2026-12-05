import OMAStatements.S_oeis_a305499
import Mathlib

open OMA.S_oeis_a305499 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a305499.main := by
  have C : ∀ c m : ℕ, ∑ i ∈ Icc 1 m, (if i ≤ c then (0 : ℤ) else 1) = m - min c m := by
    intro c m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), ih]; split_ifs <;> omega
  have hs : ∀ n, ∑ i ∈ Icc 1 (n + 1), A (n + 1 + 1 - i) i = ∑ i ∈ Icc 1 n, A (n + 1 - i) i +
      (n + 1) - ((n + 1) % 2 : ℕ) * ((n : ℤ) - min ((n + 1) / 2) n) := by
    intro n
    rw [sum_Icc_succ_top (by omega), show n + 1 + 1 - (n + 1) = 1 by omega, A.eq_2, ← C, mul_sum,
      add_sub_right_comm, ← sum_sub_distrib]
    push_cast
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.1 hi
    rw [show n + 1 + 1 - i = n - i + 2 by omega, A.eq_3, show n - i + 1 = n + 1 - i by omega,
      A000035, show n + 1 - i + i = n + 1 by omega]
    split_ifs <;> omega
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num [A211538, A]
  | succ n hn ih =>
    rw [hs]
    unfold A211538 at *
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · rw [show (2 * t + 1) % 2 = 1 by omega, show min ((2 * t + 1) / 2) (2 * t) = t by omega]
      push_cast at ih ⊢
      norm_num [pow_succ, pow_mul] at ih ⊢
      linarith
    · rw [show (2 * t + 1 + 1) % 2 = 0 by omega]
      push_cast at ih ⊢
      norm_num [pow_succ, pow_mul] at ih ⊢
      linarith
