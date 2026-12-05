import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R1.H1 := by
  intro k n p hp hkn hdiv
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← padicValNat_factorial_eq_sum p (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hi_ne : i + 1 ≠ 0 := by omega
  have hni_ne : n - i ≠ 0 := by omega
  set v := padicValNat p (i + 1)
  have hv_le : v ≤ padicValNat p (k + 1).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
      (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
  have hpow_succ : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ padicValNat p (k + 1).factorial + 1)).trans hdiv
  have hpow_i : p ^ v ∣ i + 1 := pow_padicValNat_dvd
  have hnot_i : ¬ p ^ (v + 1) ∣ i + 1 := by
    rw [padicValNat_dvd_iff_le hi_ne]
    omega
  have hsplit : (n - i) + (i + 1) = n + 1 := by omega
  have hpow_ni : p ^ v ∣ n - i := by
    have hsum : p ^ v ∣ (n - i) + (i + 1) := by
      rw [hsplit]
      exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hpow_succ
    exact (Nat.dvd_add_iff_left hpow_i).2 hsum
  have hnot_ni : ¬ p ^ (v + 1) ∣ n - i := by
    intro h
    apply hnot_i
    rw [← hsplit] at hpow_succ
    exact (Nat.dvd_add_iff_right h).2 hpow_succ
  have hle1 : v ≤ padicValNat p (n - i) := (padicValNat_dvd_iff_le hni_ne).mp hpow_ni
  have hlt2 : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
    hnot_ni ((padicValNat_dvd_iff_le hni_ne).mpr h)
  omega
