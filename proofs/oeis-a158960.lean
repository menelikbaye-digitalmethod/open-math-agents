import OMAStatements.S_oeis_a158960
open OMA.S_oeis_a158960 in
theorem OMA.solution : type_of% @OMA.S_oeis_a158960.main := by
  intro n
  obtain ⟨p, hp, h5⟩ : ∃ p : ℤ, hermiteAtOneFifth n = p / (5 : ℤ) ^ n ∧ ¬ 5 ∣ p := by
    induction n using Nat.twoStepInduction with
    | zero => exact ⟨1, by norm_num [hermiteAtOneFifth]⟩
    | one => exact ⟨2, by norm_num [hermiteAtOneFifth]⟩
    | more n ih ih1 =>
      obtain ⟨p, hp, -⟩ := ih
      obtain ⟨q, hq, hq5⟩ := ih1
      refine ⟨2 * q - 50 * ((n + 1) * p), ?_, by omega⟩
      rw [hermiteAtOneFifth, hq, hp]; push_cast; field_simp; ring
  have := Rat.den_div_eq_of_coprime (a := p) (b := 5 ^ n) (by positivity) ?_
  · rw [hp]; exact_mod_cast this
  · simpa [Int.natAbs_pow] using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 (by omega)).symm.pow_right n
