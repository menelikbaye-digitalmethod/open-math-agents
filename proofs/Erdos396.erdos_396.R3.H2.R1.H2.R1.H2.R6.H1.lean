import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6
import Mathlib

open Finset

private lemma padicValNat_factorial_eq_sum (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6.H1 := by
  constructor
  · intro k n hkn hdiv p hp hpk
    have : Fact p.Prime := ⟨hp⟩
    have hfac_ne0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
    have hpdvd_fac : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
    have hv1 : 1 ≤ padicValNat p (k + 1).factorial := one_le_padicValNat_of_dvd hfac_ne0 hpdvd_fac
    have hv_sq : padicValNat p ((k + 1).factorial ^ 2) = 2 * padicValNat p (k + 1).factorial := by
      rw [sq, padicValNat.mul hfac_ne0 hfac_ne0]; omega
    have hpow_fac : p ^ (padicValNat p (k + 1).factorial + 1) ∣ (k + 1).factorial ^ 2 := by
      rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), hv_sq]
      omega
    have hstable : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := hpow_fac.trans hdiv
    refine ⟨hstable, ?_⟩
    have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
        padicValNat p (k + 1).factorial := by
      rw [← padicValNat_factorial_eq_sum p (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi_ne : i + 1 ≠ 0 := by omega
      have hni_ne : n - i ≠ 0 := by omega
      set v := padicValNat p (i + 1)
      have hv_le : v ≤ padicValNat p (k + 1).factorial :=
        (padicValNat_dvd_iff_le hfac_ne0).mp
          (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
      have hps : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hstable
      have hpi : p ^ v ∣ i + 1 := pow_padicValNat_dvd
      have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
        rw [padicValNat_dvd_iff_le hi_ne]; omega
      have hsplit : (n - i) + (i + 1) = n + 1 := by omega
      have hpni : p ^ v ∣ n - i := by
        have hsum' : p ^ v ∣ (n - i) + (i + 1) := by
          rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
        exact (Nat.dvd_add_iff_left hpi).2 hsum'
      have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
        intro h
        apply hpi_not
        rw [← hsplit] at hps
        exact (Nat.dvd_add_iff_right h).2 hps
      have hlow := (padicValNat_dvd_iff_le hni_ne).mp hpni
      have hup : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
        hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
      omega
    omega
  · intro p n hp
    apply Finset.card_le_card_of_injOn (fun r => r + 1)
    · intro r hr
      obtain ⟨_, hdig⟩ := Finset.mem_filter.mp hr
      have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
      rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
      have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
        calc p ^ (r + 1)
            = p ^ r * p := by rw [pow_succ]
          _ ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hdig
          _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
          _ ≤ 2 * (n % (p ^ r * p)) := Nat.mul_le_mul_left 2 hquot
          _ = 2 * (n % p ^ (r + 1)) := by rw [pow_succ]
      have hle : p ^ (r + 1) ≤ 2 * n := hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _))
      have hr1_lt : r + 1 < 2 * n + 1 := by
        have h1 : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (r + 1) ≤ p ^ (r + 1) := Nat.pow_le_pow_left hp.two_le _
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hr1_lt⟩, hcarry⟩
    · intro a _ b _ hab
      exact Nat.succ.inj hab
