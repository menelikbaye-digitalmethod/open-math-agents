import OMAStatements.S_oeis_a143935

namespace OMA.R_oeis_a143935_R1

/-- The initial range whose intervals have been checked by a sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 50000 →
    ∃ p : ℕ, Nat.Prime p ∧
      (n : ℝ) ^ (Real.log 127 / Real.log 16) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Real.log 127 / Real.log 16)

/-- A uniform short-interval estimate beyond the checked range. -/
def H2 : Prop :=
  let K := Real.log 127 / Real.log 16
  ∀ x : ℝ, (50001 : ℝ) ^ K ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (1 - 1 / K)

theorem short_interval_le_power_interval {x K : ℝ} (hx : 0 < x) (hK : 1 ≤ K) :
    x ^ K + (x ^ K) ^ (1 - 1 / K) ≤ (x + 1) ^ K := by
  have hK0 : K ≠ 0 := by linarith
  have hexp : K * (1 - 1 / K) = K - 1 := by field_simp
  have hratio : 1 ≤ (x + 1) / x := (le_div_iff₀ hx).mpr (by linarith)
  have hpow : (x + 1) / x ≤ ((x + 1) / x) ^ K := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio hK
  calc
    x ^ K + (x ^ K) ^ (1 - 1 / K) = x ^ K * ((x + 1) / x) := by
      rw [← Real.rpow_mul hx.le, hexp, Real.rpow_sub_one hx.ne']
      field_simp
    _ ≤ x ^ K * (((x + 1) / x) ^ K) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx.le K)
    _ = (x + 1) ^ K := by
      rw [← Real.mul_rpow hx.le (by positivity)]
      congr 1
      field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143935.main := by
  intro hfinite hgap n hn
  by_cases hnsmall : n ≤ 50000
  · exact hfinite n hn hnsmall
  · let K := Real.log 127 / Real.log 16
    have hlog : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
    have hK : 1 ≤ K := by
      apply (le_div_iff₀ hlog).mpr
      simpa only [one_mul] using
        (Real.log_lt_log (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) < 127)).le
    have hx : (0 : ℝ) < n := by exact_mod_cast hn
    have hnlarge : (50001 : ℝ) ≤ n := by
      exact_mod_cast (show 50001 ≤ n by omega)
    obtain ⟨p, hp, hleft, hright⟩ :=
      hgap ((n : ℝ) ^ K) (Real.rpow_le_rpow (by norm_num) hnlarge (by linarith))
    refine ⟨p, hp, hleft, hright.trans ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using short_interval_le_power_interval hx hK

end OMA.R_oeis_a143935_R1
