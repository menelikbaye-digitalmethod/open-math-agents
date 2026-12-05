import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H2.R3.H1` -/

open Finset

private lemma sum_padicValNat_succ_eq_fac {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_le {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hdvd_sub : p ^ (v + 1) ∣ n - i :=
    (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr (by omega)
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega


private lemma legendre_term_eq_one_of_dvd_succ {d n : ℕ} (hd2 : 2 ≤ d) (hn : 0 < n)
    (hdvd : d ∣ n + 1) : (2 * n) / d - 2 * (n / d) = 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq; omega
  have hn_eq : n = d * (q - 1) + (d - 1) := by
    have : d * (q - 1) + d = d * q := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_n : n / d = q - 1 := by
    rw [hn_eq, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
  have h2n_eq : 2 * n = d * (2 * (q - 1) + 1) + (d - 2) := by
    have : d * (2 * (q - 1) + 1) = 2 * (d * (q - 1)) + d := by ring
    omega
  have hdiv_2n : (2 * n) / d = 2 * (q - 1) + 1 := by
    rw [h2n_eq, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 2 < d), add_zero]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro k n p hkn hfac hp hpk
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne0 : (k + 1).factorial ≠ 0 := Nat.factorial_ne_zero (k + 1)
  set L := padicValNat p (k + 1).factorial + 1
  have hv1 : 1 ≤ padicValNat p (k + 1).factorial :=
    one_le_padicValNat_of_dvd hfac_ne0 (Nat.dvd_factorial hp.pos hpk)
  have hpow_fac : p ^ L ∣ (k + 1).factorial ^ 2 := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
      padicValNat.mul hfac_ne0 hfac_ne0]
    dsimp [L]; omega
  have hpow_n1 : p ^ L ∣ n + 1 := hpow_fac.trans hfac
  have hlhs : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L := by
    calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
        ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i < k + 1 := mem_range.mp hi
          have hi_le : padicValNat p (i + 1) ≤ padicValNat p (k + 1).factorial :=
            (padicValNat_dvd_iff_le hfac_ne0).mp
              (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
          exact padicValNat_sub_le hp (by omega) hpow_n1 (by dsimp [L]; omega)
      _ = padicValNat p (k + 1).factorial := sum_padicValNat_succ_eq_fac hp (k + 1)
      _ ≤ L := Nat.le_succ _
  have hL_log : L ≤ Nat.log p (2 * n) := by
    have hle1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpow_n1
    exact Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hrhs : L ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
    calc L = ∑ _j ∈ Icc 1 L, 1 := by simp
      _ = ∑ j ∈ Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hj1, hjL⟩ := mem_Icc.mp hj
          have hpj2 : 2 ≤ p ^ j := by
            have h1 : p ≤ p ^ j := Nat.le_self_pow (by omega) p
            have h2 := hp.two_le; omega
          exact (legendre_term_eq_one_of_dvd_succ hpj2 (by omega)
            ((Nat.pow_dvd_pow p hjL).trans hpow_n1)).symm
      _ ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hL_log) (fun _ _ _ => Nat.zero_le _)
  exact hlhs.trans hrhs
