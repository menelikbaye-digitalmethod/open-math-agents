import OMAStatements.S_oeis_a121757

open OMA.S_oeis_a121757 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121757.main := by
  unfold a
  intro n
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rintro (_ | k) hk
    · simp [D]
    · rw [D]
      split_ifs <;> try omega
      · simp [show k = n by omega]
      · rw [Nat.add_sub_cancel, ← ih k (by omega), ← ih (k+1) (by omega),
          Nat.choose_succ_succ', Nat.factorial_succ (k+1)]
        ring
