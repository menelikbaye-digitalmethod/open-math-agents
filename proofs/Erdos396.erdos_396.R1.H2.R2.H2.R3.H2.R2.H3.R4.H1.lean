import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R2.H3.R4.H1`

Let `L = padicValNat p (k + 1)! + 1`. Since `p ≤ k + 1`, we have `1 ≤ padicValNat p (k + 1)!`,
so `p ^ L ∣ (k + 1)! ^ 2 ∣ n + 1`.
1. Since `(k + 1)! * n.choose (k + 1) = n.descFactorial (k + 1) = ∏_{i < k + 1} (n - i)` and
   `p ^ L ∣ n + 1` forces `padicValNat p (n - i) ≤ padicValNat p (i + 1)`, the left-hand side
   equals `∑_{i < k + 1} padicValNat p (n - i) ≤ padicValNat p (k + 1)! ≤ L`.
2. Since `p ^ L ∣ n + 1` and `n > 0`, for every `j ∈ Icc 1 L` we have `p ^ j ∣ n + 1`, hence
   `n % p ^ j = p ^ j - 1` and `(2 * n) / p ^ j - 2 * (n / p ^ j) = 1`, while `p ^ L ≤ n + 1 ≤ 2 * n`
   gives `L ≤ Nat.log p (2 * n)`. Thus `L ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`.
-/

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
    have : d * (q - 1) + d = d * q := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_n : n / d = q - 1 := by
    rw [hn_eq, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
  have h2n_eq : 2 * n = d * (2 * (q - 1) + 1) + (d - 2) := by
    have : d * (2 * (q - 1) + 1) = 2 * (d * (q - 1)) + d := by ring
    omega
  have hdiv_2n : (2 * n) / d = 2 * (q - 1) + 1 := by
    rw [h2n_eq, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt (by omega : d - 2 < d), add_zero]
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R2_H3_R4.H1 := by
  intro k n p hkn hfac hp hpk
  have : Fact p.Prime := ⟨hp⟩
  have hfac_ne0 : (Nat.factorial (k + 1)) ≠ 0 := Nat.factorial_ne_zero (k + 1)
  have hch_ne0 : Nat.choose n (k + 1) ≠ 0 := (Nat.choose_pos hkn).ne'
  set L := padicValNat p (Nat.factorial (k + 1)) + 1
  have hv1 : 1 ≤ padicValNat p (Nat.factorial (k + 1)) :=
    one_le_padicValNat_of_dvd hfac_ne0 (Nat.dvd_factorial hp.pos hpk)
  have hpow_fac : p ^ L ∣ (Nat.factorial (k + 1)) ^ 2 := by
    rw [padicValNat_dvd_iff_le (pow_ne_zero 2 hfac_ne0), sq,
      padicValNat.mul hfac_ne0 hfac_ne0]
    dsimp [L]; omega
  have hpow_n1 : p ^ L ∣ n + 1 := hpow_fac.trans hfac
  have hlhs : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ L := by
    have hmul_eq : (Nat.factorial (k + 1)) * Nat.choose n (k + 1) = n.descFactorial (k + 1) :=
      (Nat.descFactorial_eq_factorial_mul_choose n (k + 1)).symm
    have hfac_add : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
        (n.descFactorial (k + 1)).factorization p := by
      rw [← hmul_eq, Nat.factorization_mul hfac_ne0 hch_ne0, Finsupp.add_apply]
    rw [hfac_add, Nat.descFactorial_eq_prod_range]
    have hne : ∀ i ∈ range (k + 1), n - i ≠ 0 := fun i hi => by
      have := mem_range.mp hi; omega
    rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply]
    calc ∑ i ∈ range (k + 1), (n - i).factorization p
        = ∑ i ∈ range (k + 1), padicValNat p (n - i) :=
          Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
      _ ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hik : i < k + 1 := mem_range.mp hi
          have hi_le : padicValNat p (i + 1) ≤ padicValNat p (Nat.factorial (k + 1)) :=
            (padicValNat_dvd_iff_le hfac_ne0).mp
              (pow_padicValNat_dvd.trans (Nat.dvd_factorial (Nat.succ_pos i) (by omega)))
          exact padicValNat_sub_le hp (by omega) hpow_n1 (by dsimp [L]; omega)
      _ = padicValNat p (Nat.factorial (k + 1)) := sum_padicValNat_succ_eq_fac hp (k + 1)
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
          have hpj_dvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hpow_n1
          exact (legendre_term_eq_one_of_dvd_succ hpj2 (by omega) hpj_dvd).symm
      _ ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hL_log) (fun _ _ _ => Nat.zero_le _)
  exact hlhs.trans hrhs

