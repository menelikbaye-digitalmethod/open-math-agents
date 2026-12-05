import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R3
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- Since k + 1 < p, two of n - k, ..., n differ by less than p, so at most one of them is divisible by p; the sum is then that single valuation (Finset.sum_eq_single_of_mem), which is at most m.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R3.H1 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hd⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => padicValNat.eq_zero_of_not_dvd fun hd' => ?_]
    · exact h i (by simp at hi; omega)
    simp at hi hj
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd hd') (by omega)
    have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hd' hd) (by omega)
    omega
  · simp only [not_exists, not_and] at hex
    rw [Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)]
    exact m.zero_le
