import OMAStatements.S_oeis_a276513

open OMA.S_oeis_a276513 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a276513.main) := fun h => by
  have : a 4 ≤ 275867515 := Nat.sInf_le ⟨by norm_num, by
    rw [s, show (275867515 : ℕ).primeFactors = {5, 7, 11, 83, 89, 97} by
      simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]]
    decide +kernel⟩
  exact absurd (h ▸ this) (by norm_num)
