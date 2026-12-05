import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4
import Mathlib

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

private lemma two_pow_v2_succ_dvd_pred {a r : ℕ} (ha : 0 < a) (hr : r.Prime)
    (hrd : r ∣ 2 ^ a + 1) : 2 ^ (a.factorization 2 + 1) ∣ r - 1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  let s := a.factorization 2
  have hr2 : r ≠ 2 := by
    intro h2; subst h2
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    have : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hrd
    omega
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hd
    have := hr.two_le
    omega
  have hpow_neg : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hrd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hneg_ne : (-1 : ZMod r) ≠ 1 := by
    intro h
    exact h2ne (by linear_combination -h)
  let u : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h2ne
  have hu_a : u ^ a ≠ 1 := by
    intro h
    have hval := congrArg Units.val h
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at hval
    rw [hpow_neg] at hval
    exact hneg_ne hval
  have hu_2a : u ^ (2 * a) = 1 := by
    apply Units.ext
    simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [mul_comm, pow_mul, hpow_neg]
    norm_num
  have hdvd_2a : orderOf u ∣ 2 * a := orderOf_dvd_of_pow_eq_one hu_2a
  have hndvd_a : ¬ orderOf u ∣ a := fun h => hu_a (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord0 : orderOf u ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)).ne'
  have hv2_le : (orderOf u).factorization 2 ≤ (2 * a).factorization 2 :=
    (Nat.factorization_le_iff_dvd hord0 (by omega)).mpr hdvd_2a 2
  have hv2_2a : (2 * a).factorization 2 = s + 1 := by
    rw [Nat.factorization_mul (by decide) ha.ne', Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hv2_eq : (orderOf u).factorization 2 = s + 1 := by
    by_contra hne
    have hlt : (orderOf u).factorization 2 ≤ s := by omega
    apply hndvd_a
    apply (Nat.factorization_le_iff_dvd hord0 ha.ne').mp
    intro q
    by_cases hq2 : q = 2
    · subst hq2; exact hlt
    · have hle := (Nat.factorization_le_iff_dvd hord0 (by omega)).mpr hdvd_2a q
      have h2q : (2 : ℕ).factorization q = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2)]
      rw [Nat.factorization_mul (by decide) ha.ne', Finsupp.add_apply, h2q, zero_add] at hle
      exact hle
  have hpow_dvd_ord : 2 ^ (s + 1) ∣ orderOf u := by
    rw [← hv2_eq]
    exact Nat.ordProj_dvd (orderOf u) 2
  have hord_dvd_pred : orderOf u ∣ r - 1 := by
    have := orderOf_dvd_card (x := u)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr] at this
    exact this
  exact dvd_trans hpow_dvd_ord hord_dvd_pred

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4.H2 := by
  intro n hn ha5
  dsimp only
  intro p hp hpF
  have hpseed : p ∣ 2 ^ n.factorization 2 + 1 := dvd_trans hpF (fermat_dvd_seed (by omega))
  refine ⟨two_pow_v2_succ_dvd_pred (by omega) hp hpseed, ?_⟩
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hseed2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hsum, Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2m
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' hpow_dvd]
  rw [h2n_eq] at hseed2n
  have hcop_seed : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_two_right]
    exact ⟨2 ^ (n.factorization 2 - 1), by
      have : n.factorization 2 = (n.factorization 2 - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ']⟩
  have hseed_odd : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 :=
    hcop_seed.dvd_of_dvd_mul_left hseed2n
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have hpow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hpseed
    omega
  have hpdn : p ∣ n := dvd_trans (dvd_trans hpseed hseed_odd) (Nat.div_dvd_of_dvd hpow_dvd)
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpdn, hpos.ne'⟩⟩
