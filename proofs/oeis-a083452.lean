import OMAStatements.S_oeis_a083452
import Mathlib

/-! Let `R k` be `n` written `k` times. Appending a copy gives `R (k + 1) = n + 10 ^ L * R k` with
`n < 10 ^ L`, so by induction `n ^ (k + 1) + n * k ≤ R (k + 1)`. With `k = n - 1 ≥ 1` this gives
`n ^ n + n ≤ R n`, so the quotient is at least `1`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a083452.main := by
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
  have q : n ^ n + n ≤ OMA.S_oeis_a083452.concatRep n := by
    have := h (n - 1)
    rw [Nat.sub_add_cancel hn.le] at this
    exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right n (by omega)) _).trans this
  refine (Int.le_ediv_iff_mul_le (by omega)).2 ?_
  zify at q
  linarith
