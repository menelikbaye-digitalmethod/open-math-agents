import OMAStatements.S_oeis_a158233

open OMA.S_oeis_a158233

theorem OMA.solution : type_of% @OMA.S_oeis_a158233.main := by
  have hp : ∀ i, 1 ≤ (pos i).2 ∧ (pos i).2 < (pos i).1 := fun i => by
    induction i with
    | zero => simp [pos]
    | succ i ih => simp only [pos, next]; split_ifs <;> simp only <;> omega
  rintro (_ | j) h
  · omega
  have := hp j
  simp only [a, T, show j + 1 + 1 - 2 = j by omega, show j + 1 + 2 - 2 = j + 1 by omega, pos, next]
  generalize pos j = q at this ⊢
  obtain ⟨m, k⟩ := q
  simp only at this ⊢
  have v : ∀ z : ℕ, z % 9 = (z : ZMod 9).val := fun z => (ZMod.val_natCast 9 z).symm
  rw [v]
  split_ifs with h
  · rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left this.2.le 2),
      Nat.cast_sub (Nat.pow_le_pow_left h.le 2)]
    push_cast
    generalize (m : ZMod 9) = x
    generalize (k : ZMod 9) = y
    revert x y
    decide +kernel
  · obtain rfl : m = k + 1 := by omega
    rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left this.2.le 2),
      Nat.cast_sub (Nat.pow_le_pow_left (by omega : 1 ≤ k + 1 + 1) 2)]
    push_cast
    generalize (k : ZMod 9) = y
    revert y
    decide +kernel
