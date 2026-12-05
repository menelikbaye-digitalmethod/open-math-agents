import OMAStatements.S_oeis_a007062

open OMA.S_oeis_a007062

-- By induction on m: PSA m (i + 1) = PSB m i + 1 for i >= 1, since P(m) of A007062 is P(m) of A057030 shifted by one.
theorem s : ∀ m i, 1 ≤ i → PSA m (i + 1) = PSB m i + 1
  | 0, _, _ | 1, _, _ => rfl
  | m + 2, i, hi => by
    simp only [PSA, PSB, PA, PB, show i + 1 - (m + 2) - 1 = i - (m + 2) by omega]
    split_ifs <;> rw [← s] <;> (try congr 1) <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007062.main :=
  ⟨rfl, fun | k + 2, _ => by simp [a007062, a057030, PSA, PA, s]⟩
