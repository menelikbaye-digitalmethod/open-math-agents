import OMAReductions.R_Erdos396_erdos_396_R7_H2_R3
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

private lemma legendre_digits_factorial (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, (p - 1) * padicValNat p n.factorial + (Nat.digits p n).sum = n := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro n
  have := sub_one_mul_padicValNat_factorial (p := p) n
  have := Nat.digit_sum_le p n
  omega

private lemma legendre_centralBinom_digits (p n : ℕ) (hp : p.Prime) :
    (p - 1) * padicValNat p n.centralBinom + (Nat.digits p (2 * n)).sum =
      2 * (Nat.digits p n).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2n := legendre_digits_factorial p hp (2 * n)
  have hn := legendre_digits_factorial p hp n
  have hcb : (2 * n).factorial = n.centralBinom * (n.factorial * n.factorial) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hval : padicValNat p (2 * n).factorial =
      padicValNat p n.centralBinom + 2 * padicValNat p n.factorial := by
    rw [hcb, padicValNat.mul (Nat.centralBinom_pos n).ne'
        (mul_ne_zero (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)),
      padicValNat.mul (Nat.factorial_ne_zero n) (Nat.factorial_ne_zero n)]
    ring
  rw [hval] at h2n
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R3.H2 := by
  intro k n hkn hdiv p hp hp2k
  haveI : Fact p.Prime := ⟨hp⟩
  have hfact_pow : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial :=
    pow_padicValNat_dvd
  have hp_prim : p ∣ ∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hpow1 : p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
    rw [pow_succ]
    exact (Nat.mul_dvd_mul hfact_pow hp_prim).trans hdiv
  have hsum_eq :
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (k + 1).factorial := by
    rw [← padicValNat_factorial_eq_sum p (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_ne : i + 1 ≠ 0 := by omega
    have hni_ne : n - i ≠ 0 := by omega
    set v := padicValNat p (i + 1)
    have hv_le : v ≤ padicValNat p (k + 1).factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
        (pow_padicValNat_dvd.trans (Nat.dvd_factorial (by omega) (by omega)))
    have hps : p ^ (v + 1) ∣ n + 1 :=
      (Nat.pow_dvd_pow p (by omega : v + 1 ≤ padicValNat p (k + 1).factorial + 1)).trans hpow1
    have hpi : p ^ v ∣ i + 1 := pow_padicValNat_dvd
    have hni_not : ¬ p ^ (v + 1) ∣ i + 1 := by
      rw [padicValNat_dvd_iff_le hi_ne]; omega
    have hsplit : (n - i) + (i + 1) = n + 1 := by omega
    have hpni : p ^ v ∣ n - i := by
      have hsum : p ^ v ∣ (n - i) + (i + 1) := by
        rw [hsplit]; exact (Nat.pow_dvd_pow p (Nat.le_succ v)).trans hps
      exact (Nat.dvd_add_iff_left hpi).2 hsum
    have hpni_not : ¬ p ^ (v + 1) ∣ n - i := by
      intro h
      apply hni_not
      rw [← hsplit] at hps
      exact (Nat.dvd_add_iff_right h).2 hps
    have h1 := (padicValNat_dvd_iff_le hni_ne).mp hpni
    have h2 : ¬ v + 1 ≤ padicValNat p (n - i) := fun h =>
      hpni_not ((padicValNat_dvd_iff_le hni_ne).mpr h)
    omega
  rw [hsum_eq]
  have hpow0 : p ^ padicValNat p (k + 1).factorial ∣ n.centralBinom :=
    ((Nat.pow_dvd_pow p (Nat.le_succ _)).trans hpow1).trans (Nat.succ_dvd_centralBinom n)
  have hle : padicValNat p (k + 1).factorial ≤ padicValNat p n.centralBinom :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp hpow0
  have hleg := legendre_centralBinom_digits p n hp
  have hmul : (p - 1) * padicValNat p (k + 1).factorial ≤
      (p - 1) * padicValNat p n.centralBinom := Nat.mul_le_mul_left (p - 1) hle
  omega
