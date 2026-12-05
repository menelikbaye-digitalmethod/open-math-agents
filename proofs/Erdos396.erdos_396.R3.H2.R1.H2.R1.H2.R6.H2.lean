import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6.H2 := by
  intro k n p hp hkn hkp hle
  have : Fact p.Prime := ⟨hp⟩
  by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
  · obtain ⟨i, hi, hidvd⟩ := hex
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
      intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hjdvd
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hdiff : (n - j) - (n - i) = i - j := by omega
        have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
        have hle' := Nat.le_of_dvd (by omega : 0 < i - j) hd
        omega
      · have hdiff : (n - i) - (n - j) = j - i := by omega
        have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
        have hle' := Nat.le_of_dvd (by omega : 0 < j - i) hd
        omega
    rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
    have hstep1 := hle i hik hidvd
    apply hstep1.trans
    let q := (n - i) / p
    have hni_pos : 0 < n - i := by omega
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hni_pos hidvd) hp.pos
    have hnq : p * q + i = n := by
      have hmul : p * q = n - i := Nat.mul_div_cancel' hidvd
      omega
    have hq_simp : (p * q + i - i) / p = q := by
      rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left q hp.pos]
    rw [← hnq, hq_simp]
    apply Finset.card_le_card_of_injOn (fun r => r + 1)
    · intro r hr
      obtain ⟨hr_range, hdig⟩ := Finset.mem_filter.mp hr
      have hr_le : r ≤ Nat.log p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range)
      have hpow_le : p ^ r ≤ q :=
        (Nat.pow_le_pow_right hp.pos hr_le).trans (Nat.pow_log_le_self p (by omega))
      have hpow1 : p ^ (r + 1) ≤ p * q + i := by
        rw [pow_succ']
        have := Nat.mul_le_mul_left p hpow_le
        omega
      have hlog1 : r + 1 ≤ Nat.log p (p * q + i) := Nat.le_log_of_pow_le hp.one_lt hpow1
      have hdiv_p : (p * q + i) / p = q := by
        rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : i < p), add_zero]
      have hdiv_pow : (p * q + i) / p ^ (r + 1) = q / p ^ r := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlog1), ?_⟩
      dsimp only; rw [hdiv_pow]
      exact hdig
    · intro a _ b _ hab
      exact Nat.succ.inj hab
  · push Not at hex
    have hsum0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    omega
