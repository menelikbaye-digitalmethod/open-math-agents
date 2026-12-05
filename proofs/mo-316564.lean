import OMAStatements.S_mo_316564

private lemma not_quality_lt_two :
    ¬ (Real.log (2187 : ℕ) / Real.log (∏ p ∈ (625 * 2048 * 2187 : ℕ).primeFactors, (p : ℝ)) < 2) := by
  have hpf : (625 * 2048 * 2187).primeFactors = ({5} ∪ {2} ∪ {3} : Finset ℕ) := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      show (625 : ℕ) = 5 ^ 4 by norm_num,
      show (2048 : ℕ) = 2 ^ 11 by norm_num,
      show (2187 : ℕ) = 3 ^ 7 by norm_num,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_five,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  have hrad : (∏ p ∈ (625 * 2048 * 2187).primeFactors, p) = 30 := by
    rw [hpf]
    decide
  rw [← Nat.cast_prod, hrad]
  have hlog30 : 0 < Real.log (30 : ℝ) := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((30 : ℝ) ^ 2) ≤ Real.log (2187 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlog_le
  intro hlt
  push_cast at hlt hlog_le
  rw [div_lt_iff₀ hlog30] at hlt
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_316564.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact not_quality_lt_two
      (h 625 2048 2187 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide) (by norm_num))
  · exact not_quality_lt_two
      (h 625 2048 2187 (by norm_num) (by norm_num) (by norm_num)
        (by decide) (by decide) (by decide) (by norm_num) (by norm_num))
