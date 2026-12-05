import OMAStatements.S_oeis_a390112

/-!
The counterexample 10000 is due to @npnelson's original disproof.
Increasing the decimal exponent by three adds one zero base-1000 block.
This changes the sign of the alternating sum and preserves its absolute value.
-/

open OMA.S_oeis_a390112

private theorem tenPowBound (t : ℕ) : blockSum (10 ^ t) ≤ 100 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 | 1 | 2 => decide
    | k + 3 =>
      rw [pow_add, mul_comm (10 ^ k), show (10 : ℕ) ^ 3 = 1000 by decide, blockSum]
      rw [Nat.digits_base_mul (b := 1000) (by decide) (pow_pos (by decide : 0 < (10 : ℕ)) k)]
      simp only [alternating, Nat.cast_zero, zero_sub, Int.natAbs_neg]
      exact ih k (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390112.main) := by
  intro h
  obtain ⟨b, _, hb⟩ := h (10 ^ 4) (by
    intro k _ he
    change 10 ^ 4 = (10 ^ 3) ^ k at he
    rw [← pow_mul] at he
    have := Nat.pow_right_injective (by decide : 2 ≤ 10) he
    omega)
  rw [← pow_mul] at hb
  have := tenPowBound (4 * b)
  omega
