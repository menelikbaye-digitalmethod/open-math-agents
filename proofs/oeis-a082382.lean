import OMAStatements.S_oeis_a082382

open OMA.S_oeis_a082382

theorem OMA.solution : type_of% @OMA.S_oeis_a082382.main := by
  have base : ∀ n < 200, 0 < n → 0 < sumSqDigits n ∧ sumSqDigits n ≤ n + 81 ∧
      ∃ k < 16, sumSqDigits^[k] n = 1 ∨ sumSqDigits^[k] n = 4 := by decide +kernel
  suffices ∀ n, 0 < n → 0 < sumSqDigits n ∧ sumSqDigits n ≤ n + 81 ∧
      ∃ k, sumSqDigits^[k] n = 1 ∨ sumSqDigits^[k] n = 4 from fun n h => (this n h).2.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n < 200
    · obtain ⟨a, b, k, -, c⟩ := base n h hn
      exact ⟨a, b, k, c⟩
    have e : sumSqDigits n = n % 10 * (n % 10) + sumSqDigits (n / 10) := by
      simp [sumSqDigits, Nat.digits_def' (by norm_num : 1 < 10) hn]
    have := ih (n / 10) (by omega) (by omega)
    have h9 : n % 10 ≤ 9 := by omega
    have := Nat.mul_le_mul h9 h9
    obtain ⟨-, -, k, hk⟩ := ih (sumSqDigits n) (by omega) (by omega)
    exact ⟨by omega, by omega, k + 1, hk⟩
