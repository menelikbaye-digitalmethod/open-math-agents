import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2
import Mathlib

open Finset

private lemma trailing_ones_popcount :
    ∀ L n : ℕ, 0 < n → 2 ^ L ∣ n + 1 → L ≤ (Nat.digits 2 n).sum := by
  intro L
  induction L with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ L ih =>
    intro n hn hdiv
    have h2 : 2 ∣ n + 1 := (Nat.pow_dvd_pow 2 (Nat.succ_pos L)).trans hdiv
    have hmod : n % 2 = 1 := by omega
    have hdig : (Nat.digits 2 n).sum = 1 + (Nat.digits 2 (n / 2)).sum := by
      rw [Nat.digits_def' (by omega) hn, List.sum_cons, hmod]
    rw [hdig]
    have hn1 : n + 1 = 2 * (n / 2 + 1) := by omega
    have hdiv' : 2 ^ L ∣ n / 2 + 1 := by
      rw [pow_succ', hn1] at hdiv
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdiv
    by_cases hq : n / 2 = 0
    · rw [hq] at hdiv'
      have hle1 : 2 ^ L ≤ 1 := Nat.le_of_dvd (by omega) hdiv'
      have hL0 : L = 0 := by
        by_contra hne
        have : 2 ≤ 2 ^ L := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    · have hih := ih (n / 2) (by omega) hdiv'
      omega

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R2.H1 := by
  intro k n hkn hdiv
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) =
      padicValNat 2 (k + 1).factorial := by
    rw [← padicValNat_factorial_eq_sum 2 (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_ne : i + 1 ≠ 0 := by omega
    have hni_ne : n - i ≠ 0 := by omega
    set v := padicValNat 2 (i + 1)
    have hv_le : v ≤ padicValNat 2 (k + 1).factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
        (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
    have hps : 2 ^ (v + 1) ∣ n + 1 :=
      (Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ padicValNat 2 (k + 1).factorial + 1)).trans hdiv
    have hpi : 2 ^ v ∣ i + 1 := pow_padicValNat_dvd
    have hpi_not : ¬ 2 ^ (v + 1) ∣ i + 1 := by
      rw [padicValNat_dvd_iff_le hi_ne]; omega
    have hsplit : (n - i) + (i + 1) = n + 1 := by omega
    have hpni : 2 ^ v ∣ n - i := by
      have hsum' : 2 ^ v ∣ (n - i) + (i + 1) := by
        rw [hsplit]; exact (Nat.pow_dvd_pow 2 (Nat.le_succ v)).trans hps
      exact (Nat.dvd_add_iff_left hpi).2 hsum'
    have hpni_not : ¬ 2 ^ (v + 1) ∣ n - i := by
      intro h
      apply hpi_not
      rw [← hsplit] at hps
      exact (Nat.dvd_add_iff_right h).2 hps
    have hlow := (padicValNat_dvd_iff_le hni_ne).mp hpni
    have hup : ¬ v + 1 ≤ padicValNat 2 (n - i) := fun h =>
      hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
    omega
  rw [hsum]
  have hpop := trailing_ones_popcount (padicValNat 2 (k + 1).factorial + 1) n (by omega) hdiv
  omega
