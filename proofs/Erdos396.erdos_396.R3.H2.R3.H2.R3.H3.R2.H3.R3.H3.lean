import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H3 := by
  intro k n p m hp hkn hkp h
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i0, hi0, hd0⟩ := hex
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.2 (by omega))]
    · exact h i0 hi0 hd0
    · intro i hi hne
      have hik : i ≤ k := by have := Finset.mem_range.1 hi; omega
      have : ¬ p ∣ n - i := by
        intro hd
        have h1 : p ∣ (n - i0) - (n - i) := Nat.dvd_sub hd0 hd
        have h2 : p ∣ (n - i0) - (n - i) ∨ True := Or.inr trivial
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (n - i0) - (n - i) = 0 := by omega
          -- i < i0: n-i0 < n-i
          have h3 : p ∣ (n - i) - (n - i0) := Nat.dvd_sub hd hd0
          have h4 : (n - i) - (n - i0) = i0 - i := by omega
          rw [h4] at h3
          have := Nat.le_of_dvd (by omega) h3
          omega
        · have h4 : (n - i0) - (n - i) = i - i0 := by omega
          rw [h4] at h1
          have := Nat.le_of_dvd (by omega) h1
          omega
      exact padicValNat.eq_zero_of_not_dvd this
  · have hex' : ∀ i ≤ k, ¬ p ∣ n - i := fun i hi hd => hex ⟨i, hi, hd⟩
    have : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact padicValNat.eq_zero_of_not_dvd (hex' i (by have := Finset.mem_range.1 hi; omega))
    omega
