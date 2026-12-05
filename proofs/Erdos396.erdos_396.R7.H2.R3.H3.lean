import OMAReductions.R_Erdos396_erdos_396_R7_H2_R3
import Mathlib

open Finset

private lemma digits_sum_two_digit (p q r : ℕ) (hp : 1 < p) (hq0 : 0 < q) (hqp : q < p)
    (hrp : r < p) : (Nat.digits p (p * q + r)).sum = r + q := by
  have hpos : 0 < p * q + r := by nlinarith
  have hmod : (p * q + r) % p = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrp]
  have hdiv : (p * q + r) / p = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrp, add_zero]
  rw [Nat.digits_def' hp hpos, List.sum_cons, hmod, hdiv,
    Nat.digits_def' hp hq0, List.sum_cons, Nat.mod_eq_of_lt hqp, Nat.div_eq_of_lt hqp]
  simp

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R3.H3 := by
  intro k n p m hp hkn h2kp
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hsmall ⟨i, hik, hidvd⟩
    obtain ⟨q, hq⟩ := hidvd
    have hq_pos : 0 < q := by
      rcases eq_or_ne q 0 with rfl | hne
      · omega
      · omega
    have hn_eq : n = p * q + i := by omega
    have h2i : 2 * i < p := by omega
    have h2q : 2 * q < p := by nlinarith
    have hdig_n : (Nat.digits p n).sum = i + q := by
      rw [hn_eq]
      exact digits_sum_two_digit p q i hp.one_lt hq_pos (by omega) (by omega)
    have hdig_2n : (Nat.digits p (2 * n)).sum = 2 * i + 2 * q := by
      have h2n_eq : 2 * n = p * (2 * q) + 2 * i := by rw [hn_eq]; ring
      rw [h2n_eq]
      exact digits_sum_two_digit p (2 * q) (2 * i) hp.one_lt (by omega) h2q h2i
    have hni_ne : n - i ≠ 0 := by omega
    have hv_pos : 1 ≤ padicValNat p (n - i) :=
      (padicValNat_dvd_iff_le hni_ne).mp (by rw [pow_one]; exact ⟨q, hq⟩)
    have hsum_ge : padicValNat p (n - i) ≤ ∑ j ∈ Finset.range (k + 1), padicValNat p (n - j) :=
      Finset.single_le_sum (f := fun j => padicValNat p (n - j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hmul : 1 ≤ (p - 1) * (∑ j ∈ Finset.range (k + 1), padicValNat p (n - j)) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  · intro hbig hmed
    by_cases hlt : 2 * n < p ^ 2
    · have hzero : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
        Finset.sum_eq_zero fun i hi =>
          padicValNat.eq_zero_of_not_dvd (hbig hlt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      omega
    · have hge : p ^ 2 ≤ 2 * n := by omega
      by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
      · obtain ⟨i, hi, hidvd⟩ := hex
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hkp : k + 1 < p := by have := hp.two_le; omega
        have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
          intro j hj hji
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          apply padicValNat.eq_zero_of_not_dvd
          intro hjdvd
          rcases lt_or_gt_of_ne hji with hlt' | hgt'
          · have hdiff : (n - j) - (n - i) = i - j := by omega
            have hd : p ∣ i - j := by rw [← hdiff]; exact Nat.dvd_sub hjdvd hidvd
            have hle := Nat.le_of_dvd (by omega : 0 < i - j) hd
            omega
          · have hdiff : (n - i) - (n - j) = j - i := by omega
            have hd : p ∣ j - i := by rw [← hdiff]; exact Nat.dvd_sub hidvd hjdvd
            have hle := Nat.le_of_dvd (by omega : 0 < j - i) hd
            omega
        rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
        exact hmed hge i hik hidvd
      · push Not at hex
        have hsum0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
          Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
        omega
