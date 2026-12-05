import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R2.H2 := by
  intro k n hkn hdiv p hp _ hp2k
  set F := (k + 1).factorial.factorization p
  have hpowFact : p ^ F ∣ (k + 1).factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 le_rfl
  have hprim : p ∣ ∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hstable : p ^ (F + 1) ∣ n + 1 := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hpowFact hprim).trans hdiv
  have hwin : (Nat.descFactorial n (k + 1)).factorization p = F := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
        have := Finset.mem_range.mp hi; omega)]
    have hfac_prod : (k + 1).factorial = ∏ i ∈ Finset.range (k + 1), (i + 1) :=
      Nat.factorial_eq_prod_range_add_one (k + 1)
    change ∑ i ∈ Finset.range (k + 1), (n - i).factorization p = (k + 1).factorial.factorization p
    rw [hfac_prod, Nat.factorization_prod_apply (fun i _ => by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hni_ne : n - i ≠ 0 := by omega
    have hi_ne : i + 1 ≠ 0 := by omega
    set v := (i + 1).factorization p
    have hv_le : v ≤ F :=
      Nat.factorization_le_factorization_of_dvd_right (Nat.dvd_factorial (by omega) (by omega))
        hi_ne (Nat.factorial_ne_zero _)
    have hps : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hstable
    have hpi : p ^ v ∣ i + 1 := (hp.pow_dvd_iff_le_factorization hi_ne).2 le_rfl
    have hpi_not : ¬ p ^ (v + 1) ∣ i + 1 := by
      rw [hp.pow_dvd_iff_le_factorization hi_ne]; omega
    have hsplit : (n - i) + (i + 1) = n + 1 := by omega
    have hpni : p ^ v ∣ n - i := by
      have hsum : p ^ v ∣ (n - i) + (i + 1) := by
        rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
      exact (Nat.dvd_add_iff_left hpi).2 hsum
    have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
      intro h
      apply hpi_not
      rw [← hsplit] at hps
      exact (Nat.dvd_add_iff_right h).2 hps
    have hlow := (hp.pow_dvd_iff_le_factorization hni_ne).1 hpni
    have hup : ¬ v + 1 ≤ (n - i).factorization p := fun h =>
      hpni_not ((hp.pow_dvd_iff_le_factorization hni_ne).2 h)
    omega
  rw [hwin]
  have hsup : p ^ F ∣ Nat.centralBinom n :=
    ((Nat.pow_dvd_pow p (Nat.le_succ F)).trans hstable).trans (Nat.succ_dvd_centralBinom n)
  exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').1 hsup
