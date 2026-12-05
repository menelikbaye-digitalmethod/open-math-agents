import OMAStatements.S_oeis_a173528
import Mathlib

/-!
Proof. Take K = n. For k >= n we have n - 1 < 8 ^ k, so the base 8 digits of 8 ^ k + (n - 1) are
the digits of n - 1, then zeroes, then one digit 1 (`Nat.digits_append_zeroes_append_digits`).
-/

open OMA.S_oeis_a173528 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173528.main := fun n _ => ⟨n, fun k hk => by
  have h : n - 1 < 8 ^ k := by
    have := Nat.lt_pow_self (n := k) (show 1 < 8 by norm_num)
    omega
  have e := Nat.digits_append_zeroes_append_digits (n := n - 1) (m := 1)
    (k := k - (Nat.digits 8 (n - 1)).length) (show 1 < 8 by norm_num) one_pos
  rw [Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by norm_num) _).2 h)] at e
  refine ⟨by omega, ?_⟩
  rw [rowEntry, a, A053829, A053829, add_comm, ← mul_one (8 ^ k), ← e]
  simp [add_comm]⟩
