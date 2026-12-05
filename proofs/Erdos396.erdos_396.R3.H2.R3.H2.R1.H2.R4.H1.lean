import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1`

For any prime `p > k + 1` and `n > k`, at most one `j ∈ range (k + 1)` satisfies `p ∣ n - j`.
All other terms in `∑ j ∈ range (k + 1), padicValNat p (n - j)` vanish, so the sum equals
`padicValNat p (n - i)` for a single `i ≤ k`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hkn hkp
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · obtain ⟨i, hi, hpi⟩ := hex
    refine ⟨i, hi, ?_⟩
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hndvd : ¬ p ∣ n - j := by
        intro hpj
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hdiff : (n - j) - (n - i) = i - j := by omega
          have hd : p ∣ i - j := by
            rw [← hdiff]
            exact Nat.dvd_sub hpj hpi
          have hpos : 0 < i - j := by omega
          have hle : p ≤ i - j := Nat.le_of_dvd hpos hd
          omega
        · have hdiff : (n - i) - (n - j) = j - i := by omega
          have hd : p ∣ j - i := by
            rw [← hdiff]
            exact Nat.dvd_sub hpi hpj
          have hpos : 0 < j - i := by omega
          have hle : p ≤ j - i := Nat.le_of_dvd hpos hd
          omega
      exact padicValNat.eq_zero_of_not_dvd hndvd
    · intro hi_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_not
  · push_neg at hex
    refine ⟨0, Nat.zero_le k, ?_⟩
    rw [padicValNat.eq_zero_of_not_dvd (hex 0 (Nat.zero_le k))]
    apply Finset.sum_eq_zero
    intro j hj
    exact padicValNat.eq_zero_of_not_dvd (hex j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
