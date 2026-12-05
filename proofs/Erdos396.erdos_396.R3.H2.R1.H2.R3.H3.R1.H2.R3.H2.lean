import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R3
-- Credit: @futurum-dev

/-! Since p > k + 1, at most one of n, n - 1, ..., n - k is divisible by p (two of them differ by at most k < p),
so the sum of the valuations is a single term (or zero), which is at most B. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H2 := by
  intro p k n B hp hkp hkn hB
  by_cases hex : ∃ i0, i0 ≤ k ∧ p ∣ n - i0
  · obtain ⟨i0, hi0, hdvd⟩ := hex
    have hsingle : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
        = padicValNat p (n - i0) := by
      apply Finset.sum_eq_single i0
      · intro j hj hne'
        have hj' := Finset.mem_range.mp hj
        apply padicValNat.eq_zero_of_not_dvd
        intro hdj
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · have h1 : p ∣ (n - j) - (n - i0) := Nat.dvd_sub hdj hdvd
          have h2 : (n - j) - (n - i0) = i0 - j := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
        · have h1 : p ∣ (n - i0) - (n - j) := Nat.dvd_sub hdvd hdj
          have h2 : (n - i0) - (n - j) = j - i0 := by omega
          rw [h2] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsingle]
    exact hB i0 hi0
  · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd (fun hd =>
        hex ⟨i, by have := Finset.mem_range.mp hi; omega, hd⟩))
    rw [hzero]
    exact Nat.zero_le _
