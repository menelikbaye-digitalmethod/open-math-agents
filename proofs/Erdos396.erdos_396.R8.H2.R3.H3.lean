import OMAReductions.R_Erdos396_erdos_396_R8_H2_R3
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R3.H3 := by
  intro k n p hp hkn
  constructor
  · have hdesc_eq : Nat.descFactorial n (k + 1) = (k + 1).factorial * Nat.choose n (k + 1) :=
      Nat.descFactorial_eq_factorial_mul_choose n (k + 1)
    have hch_ne : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
    rw [hdesc_eq, Nat.factorization_mul (Nat.factorial_ne_zero _) hch_ne]
    rfl
  · intro h2kp m hle
    have hkp : k + 1 < p := by have := hp.two_le; omega
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
        have := Finset.mem_range.mp hi; omega)]
    by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
    · obtain ⟨i, hi, hidvd⟩ := hex
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i → (n - j).factorization p = 0 := by
        intro j hj hji
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        apply Nat.factorization_eq_zero_of_not_dvd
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
      exact hle i hik hidvd
    · push Not at hex
      have hsum0 : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd (hex i hi)
      omega
