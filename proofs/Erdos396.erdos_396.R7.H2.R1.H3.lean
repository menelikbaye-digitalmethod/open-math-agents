import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1
import Mathlib

open Finset

private lemma digits_sum_le_add (p : ℕ) (hp : 1 < p) :
    ∀ s a b : ℕ, a + b ≤ s →
      (Nat.digits p (a + b)).sum ≤ (Nat.digits p a).sum + (Nat.digits p b).sum := by
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp
  | succ s ih =>
    intro a b hab
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hpos : 0 < a + b := by omega
    have hda : (Nat.digits p a).sum = a % p + (Nat.digits p (a / p)).sum := by
      rw [Nat.digits_def' hp (Nat.pos_of_ne_zero ha), List.sum_cons]
    have hdb : (Nat.digits p b).sum = b % p + (Nat.digits p (b / p)).sum := by
      rw [Nat.digits_def' hp (Nat.pos_of_ne_zero hb), List.sum_cons]
    have hdab : (Nat.digits p (a + b)).sum = (a + b) % p + (Nat.digits p ((a + b) / p)).sum := by
      rw [Nat.digits_def' hp hpos, List.sum_cons]
    rw [hda, hdb, hdab]
    have h1 := Nat.div_add_mod a p
    have h2 := Nat.div_add_mod b p
    have hra : a % p < p := Nat.mod_lt a (by omega)
    have hrb : b % p < p := Nat.mod_lt b (by omega)
    by_cases hc : a % p + b % p < p
    · have hmod : (a + b) % p = a % p + b % p := by
        have hsum : a + b = p * (a / p + b / p) + (a % p + b % p) := by linarith
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have hdiv : (a + b) / p = a / p + b / p := by
        have hsum : a + b = p * (a / p + b / p) + (a % p + b % p) := by linarith
        rw [hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
      have hlt : a / p + b / p ≤ s := by
        have hpa : 2 * (a / p) ≤ p * (a / p) := Nat.mul_le_mul_right _ (by omega)
        have hpb : 2 * (b / p) ≤ p * (b / p) := Nat.mul_le_mul_right _ (by omega)
        have hsum_ge : 2 * (a / p + b / p) ≤ a + b := by omega
        omega
      have hih := ih (a / p) (b / p) hlt
      rw [hmod, hdiv]
      omega
    · have hsum : a + b = p * (a / p + b / p + 1) + (a % p + b % p - p) := by
        have hmul : p * (a / p + b / p + 1) = p * (a / p) + p * (b / p) + p := by ring
        omega
      have hrem : a % p + b % p - p < p := by omega
      have hmod : (a + b) % p = a % p + b % p - p := by
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      have hdiv : (a + b) / p = (a / p + b / p) + 1 := by
        rw [hsum, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hrem, add_zero]
      have hlt1 : a / p + b / p + 1 ≤ s := by
        have hmul : p * (a / p + b / p) = p * (a / p) + p * (b / p) := by ring
        have h2le : 2 * (a / p + b / p) + 2 ≤ a + b := by nlinarith
        omega
      have hih1 := ih (a / p + b / p) 1 hlt1
      have hih2 := ih (a / p) (b / p) (by omega)
      have hd1 : (Nat.digits p 1).sum = 1 := by
        rw [Nat.digits_def' hp (by omega), Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp]
        simp
      rw [hmod, hdiv]
      omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H3 := by
  intro k n p hp hkn hkp hsingle
  haveI : Fact p.Prime := ⟨hp⟩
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
        have hd : p ∣ i - j := by
          rw [← hdiff]
          exact Nat.dvd_sub hjdvd hidvd
        have hle := Nat.le_of_dvd (by omega : 0 < i - j) hd
        omega
      · have hdiff : (n - i) - (n - j) = j - i := by omega
        have hd : p ∣ j - i := by
          rw [← hdiff]
          exact Nat.dvd_sub hidvd hjdvd
        have hle := Nat.le_of_dvd (by omega : 0 < j - i) hd
        omega
    rw [Finset.sum_eq_single i hzero (fun h => (h hi).elim)]
    exact hsingle i hik hidvd
  · push_neg at hex
    have hsum0 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    rw [hsum0, mul_zero, zero_add]
    have h2 : 2 * n = n + n := by omega
    rw [h2]
    have hle := digits_sum_le_add p hp.one_lt (n + n) n n le_rfl
    omega
