import OMAStatements.S_oeis_a216440

open OMA.S_oeis_a216440

theorem deck_inv (k m j : ℕ) (hj : j < 2 * k) :
    deck k m j < 2 * k ∧ ((2 ^ m * (deck k m j + 1) : ℕ) : ZMod (2 * k + 1)) = (j + 1 : ℕ) := by
  rw [ZMod.natCast_eq_natCast_iff]
  induction m generalizing j with
  | zero => simp [deck, hj]; rfl
  | succ m ih =>
    refine (ih _ (by unfold src; split_ifs <;> omega)).imp_right fun b => ?_
    rw [deck, pow_succ', mul_assoc]
    refine (b.mul_left 2).trans ?_
    unfold src; split_ifs
    · rw [show 2 * (k + j / 2 + 1) = 2 * k + 1 + (j + 1) by omega]; exact Nat.add_modEq_left
    · rw [show 2 * (j / 2 + 1) = j + 1 by omega]

theorem rev_iff (k m : ℕ) : Reverses k m ↔ 2 * k + 1 ∣ 2 ^ m + 1 := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [Reverses]
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have := (deck_inv k m 0 (by omega)).2
    have hz := ZMod.natCast_self (2 * k + 1)
    rw [h _ (by omega), show 2 * k - 1 - 0 + 1 = 2 * k by omega] at this
    push_cast at *
    linear_combination 2 ^ m * hz - this
  · intro h j hj
    obtain ⟨a, b⟩ := deck_inv k m j hj
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) ((ZMod.natCast_eq_zero_iff (deck k m j + j + 2) (2 * k + 1)).1 (by
      push_cast at *
      linear_combination (↑(deck k m j) + 1) * h - b)) (by omega)
    omega

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a216440.main := by
  rintro (_ | k) h <;> simp_all [shuffles, a, rev_iff, Nat.mul_add]
