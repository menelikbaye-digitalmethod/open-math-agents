import OMAStatements.S_oeis_a136809

open OMA.S_oeis_a136809 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136809.main) := by
  intro h
  -- Michael S. Branicky's counterexample from the OEIS entry.
  let k : ℕ := 110010000010100001010000010011
  have bounded (x b : ℕ) (hx : x < 10 ^ b) (hd : ∀ i : Fin b, digit x i ≤ 3) :
      ∀ i, digit x i ≤ 3 := by
    intro i
    by_cases hi : i < b
    · exact hd ⟨i, hi⟩
    · have : x / 10 ^ i = 0 :=
        Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [digit, this]
  have hk : IsTerm k :=
    ⟨bounded k 30 (by decide +kernel) (by decide +kernel),
     bounded (k ^ 2) 60 (by decide +kernel) (by decide +kernel)⟩
  exact (h k hk).2.2 ⟨0, 2, 28, by decide +kernel⟩
