import OMAStatements.S_oeis_a053829

-- Problem: A053829: Sum of digits of (n written in base 8).
-- First proof: @agchua. Shorter proof: @Alexander39t51.
-- Idea: for j < 8^k the base-8 digits of 8^k + j are those of j, padded with zeros, then a 1.

open OMA.S_oeis_a053829 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053829.main := by
  intro n _
  refine ⟨n, fun k hk => ?_⟩
  have h : n < 8 ^ k := (Nat.lt_pow_self (by norm_num)).trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (b := 8) (k := k) (by norm_num) (n - 1)).2 (by omega))
  have := Nat.digits_append_zeroes_append_digits (k := t) (by norm_num : 1 < 8) one_pos (n := n - 1)
  rw [← ht, mul_one] at this
  refine ⟨by omega, ?_⟩
  rw [rowEntry, A173528, a, a, add_comm, ← this]
  simp [add_comm]
