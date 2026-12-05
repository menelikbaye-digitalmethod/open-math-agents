import OMAReductions.R_mse_5100758_R1_H2_R1

/-! A floor-and-remainder bound for the endpoint digit. -/
-- Credit: @DTitovAI

open Real

theorem OMA.solution : OMA.R_mse_5100758_R1_H2_R1.H2 := by
  intro B n hn hBn m h
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let z := (n : ℝ) ^ n / (2 * π) - (m : ℝ)
  change |z| ≤ (B : ℝ) / (n : ℝ) at h
  have hs : |z * (n : ℝ)| ≤ (B : ℝ) := by
    rw [abs_mul, abs_of_nonneg hnpos.le]
    exact (le_div_iff₀ hnpos).mp h
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  let t : ℤ := ⌊z * (n : ℝ)⌋
  have htlo : -(B : ℤ) ≤ t := Int.le_floor.mpr (by exact_mod_cast hlo)
  have hthi : t ≤ (B : ℤ) := Int.floor_le_iff.mpr (by exact_mod_cast hhi.trans_lt (lt_add_one _))
  have htranslate : (n : ℝ) ^ (n + 1) / (2 * π) =
      z * (n : ℝ) + ((m * (n : ℤ) : ℤ) : ℝ) := by
    dsimp [z]
    push_cast
    rw [pow_succ]
    ring
  change min (⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ % (n : ℤ))
    ((n : ℤ) - 1 - ⌊(n : ℝ) ^ (n + 1) / (2 * π)⌋ % (n : ℤ)) ≤ (B : ℤ)
  rw [htranslate, Int.floor_add_intCast, Int.add_mul_emod_self_right]
  change min (t % (n : ℤ)) ((n : ℤ) - 1 - t % (n : ℤ)) ≤ (B : ℤ)
  by_cases ht : 0 ≤ t
  · rw [Int.emod_eq_of_lt ht (by omega)]
    exact (min_le_left _ _).trans hthi
  · have hrem : t % (n : ℤ) = t + (n : ℤ) := by
      rw [← Int.add_emod_right t (n : ℤ), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]
    exact (min_le_right _ _).trans (by omega)
