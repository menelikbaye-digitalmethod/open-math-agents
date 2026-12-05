import OMAStatements.S_oeis_a083451
import Mathlib

/-! Let `R k` be `n` written `k` times. Appending a copy gives `R (k + 1) = n + 10 ^ L * R k` with
`n < 10 ^ L`, so by induction `n ^ (k + 1) + n * k ≤ R (k + 1)`; take `k = n - 1`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a083451.main := by
  intro n hn
  have h : ∀ k, n ^ (k + 1) + n * k ≤
      Nat.ofDigits 10 (List.replicate (k + 1) (Nat.digits 10 n)).flatten := by
    intro k
    induction k with
    | zero => simp [Nat.ofDigits_digits]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, Nat.ofDigits_append, Nat.ofDigits_digits]
      have t : n + 1 ≤ 10 ^ (Nat.digits 10 n).length := Nat.lt_base_pow_length_digits (by norm_num)
      nlinarith [Nat.mul_le_mul t ih, pow_succ n (k + 1), Nat.zero_le (n * n * k),
        Nat.zero_le (n ^ (k + 1))]
  have := h (n - 1)
  rw [Nat.sub_add_cancel hn.le] at this
  have p := Nat.mul_pos (Nat.zero_lt_of_lt hn) (Nat.sub_pos_of_lt hn)
  exact sub_pos.2 (by exact_mod_cast (Nat.lt_add_of_pos_right p).trans_le this)
