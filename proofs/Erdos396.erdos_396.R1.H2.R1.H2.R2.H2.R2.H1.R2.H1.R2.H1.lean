import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H1.R2.H1 via elementary Mertens estimates
from Legendre's factorial formula and Chebyshev's primorial bound.
-/

open Finset

private lemma pow_le_three_pow_mul_fact (n : ℕ) :
    (n : ℝ) ^ n ≤ (3 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · norm_num
    · have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hratio : ((m + 2 : ℝ) / (m + 1 : ℝ)) ^ (m + 1) ≤ (3 : ℝ) := by
        have h1 : (m + 2 : ℝ) / (m + 1 : ℝ) = 1 + 1 / (m + 1 : ℝ) := by field_simp; ring
        rw [h1]
        have h2 : (1 + 1 / (m + 1 : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / (m + 1 : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / (m + 1 : ℝ))) ^ (m + 1) := by
                gcongr
                linarith [Real.add_one_le_exp (1 / (m + 1 : ℝ))]
            _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / (m + 1 : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by
                congr 1; push_cast; field_simp
        linarith [Real.exp_one_lt_d9]
      have hstep : ((m + 2 : ℝ)) ^ (m + 1) ≤ 3 * ((m + 1 : ℝ)) ^ (m + 1) := by
        have hpos : (0 : ℝ) < ((m + 1 : ℝ)) ^ (m + 1) := by positivity
        rw [div_pow, div_le_iff₀ hpos] at hratio
        exact hratio
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m + 2 : ℝ) := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m + 1 : ℝ) := by push_cast; ring
      rw [hcast, pow_succ, Nat.factorial_succ]
      push_cast
      rw [hcast1] at ih
      calc (m + 2 : ℝ) ^ (m + 1) * (m + 2 : ℝ)
          ≤ (3 * (m + 1 : ℝ) ^ (m + 1)) * (m + 2 : ℝ) := by gcongr
        _ ≤ (3 * ((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) * (m + 2 : ℝ) := by gcongr
        _ = (3 : ℝ) ^ (m + 1 + 1) * ((m + 1 + 1 : ℝ) * ((m + 1).factorial : ℝ)) := by
            ring

private lemma fact_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_fact_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p : ℝ) ^ (n.factorial.factorization p) := by
    have h := Nat.factorization_prod_pow_eq_self hne
    rw [Finsupp.prod] at h
    have h' : (n.factorial : ℝ) =
        ((∏ p ∈ n.factorial.factorization.support, p ^ n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [h', Nat.support_factorization, Nat.cast_prod]
    exact prod_congr rfl (fun p _ => by push_cast; rfl)
  rw [hprod, Real.log_prod]
  · have hpf : n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, mem_Icc, ne_eq, hne, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hdvd⟩
        exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
      · rintro ⟨⟨_, hpn⟩, hp⟩
        exact ⟨hp, (hp.dvd_factorial).mpr hpn⟩
    rw [hpf]
    refine sum_congr rfl (fun p hp => ?_)
    have hprime : p.Prime := (mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def n.factorial hprime]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)

private lemma sum_geom_linear_le (K : ℕ) :
    ∑ j ∈ range K, ((j + 1 : ℝ) / (2 : ℝ) ^ j) ≤ 4 := by
  have h : ∀ k : ℕ, ∑ j ∈ range k, ((j + 1 : ℝ) / (2 : ℝ) ^ j) =
      4 - (k + 2 : ℝ) / (2 : ℝ) ^ (k - 1) ∨ k = 0 := by
    intro k
    induction k with
    | zero => exact Or.inr rfl
    | succ m ih =>
      left
      rcases m with _ | r
      · simp; norm_num
      · rcases ih with hih | h0
        · rw [sum_range_succ, hih]
          have hpow : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
          simp only [Nat.add_sub_cancel]
          rw [hpow]
          push_cast
          field_simp
          ring
        · omega
  rcases h K with hK | rfl
  · rw [hK]
    have hnn : (0 : ℝ) ≤ (K + 2 : ℝ) / (2 : ℝ) ^ (K - 1) := by positivity
    linarith
  · simp

private lemma sum_log_div_p_mul_pred_le (n : ℕ) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 * Real.log 2 := by
  let K := Nat.log 2 n + 1
  have hmaps : ∀ p ∈ (Icc 1 n).filter Nat.Prime, Nat.log 2 p ∈ range K := by
    intro p hp
    rw [mem_range]
    have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact Nat.lt_succ_of_le (Nat.log_mono_right hpn)
  have hsplit := sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 p)
    (f := fun p => Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) hmaps
  rw [← hsplit]
  have hblock : ∀ j ∈ range K,
      ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j),
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := by
    intro j _
    let S := ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j)
    by_cases h0 : j = 0
    · subst h0
      have hSe : S = ∅ := by
        ext p
        simp only [S, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
        intro ⟨_, hp⟩ hlog
        have : 1 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by simpa using hp.two_le)
        omega
      change ∑ p ∈ S, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ _
      rw [hSe, sum_empty]
      positivity
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero h0
      have hSsub : S ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
        intro p hp
        have hprime : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
        have hlog : Nat.log 2 p = j := (mem_filter.mp hp).2
        rw [mem_Ico]
        exact ⟨hlog ▸ Nat.pow_log_le_self 2 hprime.ne_zero,
               hlog ▸ Nat.lt_pow_succ_log_self (by decide) p⟩
      have hScard : S.card ≤ 2 ^ j := by
        calc S.card ≤ (Ico (2 ^ j) (2 ^ (j + 1))).card := card_le_card hSsub
          _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
          _ = 2 ^ j := by rw [pow_succ]; omega
      have hterm : ∀ p ∈ S,
          Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
            ((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) := by
        intro p hp
        have hmem := mem_Ico.mp (hSsub hp)
        have hp2 : (2 : ℝ) ^ j ≤ (p : ℝ) := by exact_mod_cast hmem.1
        have hp_lt : (p : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hmem.2
        have hppos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp2
        have hlog_le : Real.log (p : ℝ) ≤ (j + 1 : ℝ) * Real.log 2 := by
          have h1 : Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
            Real.log_le_log hppos hp_lt.le
          rw [Real.log_pow] at h1
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have hpred : (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) - 1 := by
          have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
          have h2pos : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ _ (by decide)
          have : 2 ^ (j - 1) + 1 ≤ p := by omega
          have hR : ((2 ^ (j - 1) + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
          push_cast at hR
          linarith
        have hden : (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) ≤ (p : ℝ) * ((p : ℝ) - 1) :=
          mul_le_mul hp2 hpred (by positivity) (by positivity)
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) := by positivity
        exact div_le_div₀ (by positivity) hlog_le hden_pos hden
      calc ∑ p ∈ S, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ _p ∈ S, ((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1)) :=
            sum_le_sum hterm
        _ = (S.card : ℝ) * (((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
            simp
        _ ≤ (2 : ℝ) ^ j * (((j + 1 : ℝ) * Real.log 2) / ((2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1))) := by
            have hSc : (S.card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hScard
            gcongr
        _ = 2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := by
            have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
            have hne1 : (2 : ℝ) ^ j ≠ 0 := by positivity
            have hne2 : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
            field_simp
            rw [h2j]
            ring
  calc ∑ j ∈ range K, ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => Nat.log 2 p = j),
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ j ∈ range K, 2 * Real.log 2 * ((j + 1 : ℝ) / (2 : ℝ) ^ j) := sum_le_sum hblock
    _ = 2 * Real.log 2 * ∑ j ∈ range K, ((j + 1 : ℝ) / (2 : ℝ) ^ j) := (mul_sum ..).symm
    _ ≤ 2 * Real.log 2 * 4 := by
        have := sum_geom_linear_le K
        have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
    _ = 8 * Real.log 2 := by ring

private lemma mertens_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - Real.log 3 - 8 * Real.log 2 ≤
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lb : (n : ℝ) * Real.log n - (n : ℝ) * Real.log 3 ≤ Real.log (n.factorial : ℝ) := by
    have h1 := pow_le_three_pow_mul_fact n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    linarith
  have hpadic_ub : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    haveI : Fact p.Prime := ⟨hprime⟩
    have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
    have hltR : ((p - 1 : ℕ) : ℝ) * (padicValNat p n.factorial : ℝ) < (n : ℝ) := by exact_mod_cast hlt
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_le
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
    rw [Nat.cast_sub hprime.one_le, Nat.cast_one] at hltR
    have hle1 : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      (le_div_iff₀ (by linarith)).mpr (by linarith)
    have heq : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsum_ub : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_fact_eq_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun p hp => ?_)
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have h := hpadic_ub p hp
    have hmul := mul_le_mul_of_nonneg_right h hlogp
    linarith [show (n : ℝ) * (Real.log p / (p : ℝ)) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =
      ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p by ring]
  have herr := sum_log_div_p_mul_pred_le n
  have hcomb : (n : ℝ) * (Real.log n - Real.log 3 - 8 * Real.log 2) ≤
      (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) := by
    nlinarith
  exact le_of_mul_le_mul_left hcomb hnR

private lemma mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ub : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast fact_le_pow n
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hterm : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p ≤ (padicValNat p n.factorial : ℝ) * Real.log p := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    haveI : Fact p.Prime := ⟨hprime⟩
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv_le : n / p ≤ padicValNat p n.factorial := by
      rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
      have h1mem : 1 ∈ Ico 1 (Nat.log p n + 1) := by
        rw [mem_Ico]
        exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt (by simpa using hpn))⟩
      have hle := single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
      simpa using hle
    have hfloor : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        nlinarith
      have hltR : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      have h1 : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr (by linarith)
      linarith
    have hleR : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by exact_mod_cast hdiv_le
    have hdiff : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) := hfloor.trans hleR
    have hmul := mul_le_mul_of_nonneg_right hdiff hlogp
    linarith [show ((n : ℝ) / (p : ℝ) - 1) * Real.log p = (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p by ring]
  have hsum_lb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) -
      (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_fact_eq_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum hterm
  have htheta : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p ≤ (n : ℝ) * Real.log 4 := by
    have hprim_eq : ((primorial n : ℕ) : ℝ) = ∏ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) := by
      rw [primorial, Nat.cast_prod]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩
    have hlog_prim : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p = Real.log (primorial n : ℝ) := by
      rw [hprim_eq, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
    rw [hlog_prim]
    have h4 : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    have hpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
    calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos h4
      _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]
  have hcomb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hnR

private lemma interval_recip_lb {b m : ℕ} (hb : 2 ^ 30 ≤ b) (hm : 1 ≤ m) :
    (1 : ℝ) / (2 * (m + 1 : ℝ)) ≤
      ∑ p ∈ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hb2 : 2 ≤ b := le_trans (by decide) hb
  have hbm : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
  have hbm1 : 1 ≤ b ^ (m + 1) := Nat.one_le_pow (m + 1) b (by omega)
  have hlow := mertens_lower (b ^ (m + 1)) hbm1
  have hhigh := mertens_upper (b ^ m) hbm
  have hsplit : ∑ p ∈ (Icc 1 (b ^ (m + 1))).filter Nat.Prime, Real.log p / (p : ℝ) =
      (∑ p ∈ (Icc 1 (b ^ m)).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ p ∈ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime, Real.log p / (p : ℝ)) := by
    have hle : b ^ m ≤ b ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    have hdisj : Disjoint ((Icc 1 (b ^ m)).filter Nat.Prime) ((Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hunion : (Icc 1 (b ^ m)).filter Nat.Prime ∪ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime =
        (Icc 1 (b ^ (m + 1))).filter Nat.Prime := by
      ext p
      simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hle⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p ≤ b ^ m
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    rw [← sum_union hdisj, hunion]
  have hlog_diff : Real.log ((b ^ (m + 1) : ℕ) : ℝ) - Real.log ((b ^ m : ℕ) : ℝ) = Real.log (b : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h1 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    simpa using h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h1 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_pow]
    norm_num
  have hlogb : 30 * Real.log 2 ≤ Real.log (b : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 30) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hb)
    rw [Real.log_pow] at h1
    simpa using h1
  have hband_log : Real.log (b : ℝ) / 2 ≤
      ∑ p ∈ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime, Real.log p / (p : ℝ) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hband_ub : ∑ p ∈ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime, Real.log p / (p : ℝ) ≤
      ((m + 1 : ℝ) * Real.log (b : ℝ)) *
        (∑ p ∈ (Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum (fun p hp => ?_)
    have hple : (p : ℝ) ≤ (b : ℝ) ^ (m + 1) := by
      exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp : Real.log (p : ℝ) ≤ (m + 1 : ℝ) * Real.log (b : ℝ) := by
      have h1 := Real.log_le_log hppos hple
      rw [Real.log_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hdiv := div_le_div_of_nonneg_right hlogp hppos.le
    simpa [div_eq_mul_inv, mul_assoc] using hdiv
  have hlogb_pos : (0 : ℝ) < Real.log (b : ℝ) := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m + 1 : ℝ))]
  nlinarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2.H1 := by
  refine ⟨120 ^ 18, by positivity, 2 ^ 30, ?_⟩
  intro b hb
  let A := (Ioc (b ^ 4) (b ^ 5)).filter Nat.Prime
  let J := (Ioc (b ^ 5) (b ^ 6)).filter Nat.Prime
  have hA_real : (1 : ℝ) / 10 ≤ ∑ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    have h := interval_recip_lb (m := 4) hb (by decide)
    norm_num at h
    simpa [A, one_div] using h
  have hJ_real : (1 : ℝ) / 12 ≤ ∑ q ∈ J, (1 : ℝ) / (q : ℝ) := by
    have h := interval_recip_lb (m := 5) hb (by decide)
    norm_num at h
    simpa [J, one_div] using h
  have hA : (1 : ℚ) / 10 ≤ ∑ p ∈ A, (1 : ℚ) / (p : ℚ) := by
    have : (((1 : ℚ) / 10 : ℚ) : ℝ) ≤ ((∑ p ∈ A, (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hA_real
    exact_mod_cast this
  have hJ : (1 : ℚ) / 12 ≤ ∑ q ∈ J, (1 : ℚ) / (q : ℚ) := by
    have : (((1 : ℚ) / 12 : ℚ) : ℝ) ≤ ((∑ q ∈ J, (1 : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact hJ_real
    exact_mod_cast this
  have hprod : (1 : ℚ) / 120 ≤ (∑ p ∈ A, (1 : ℚ) / (p : ℚ)) * (∑ q ∈ J, (1 : ℚ) / (q : ℚ)) := by
    calc (1 : ℚ) / 120 = ((1 : ℚ) / 10) * ((1 : ℚ) / 12) := by norm_num
      _ ≤ (∑ p ∈ A, (1 : ℚ) / (p : ℚ)) * (∑ q ∈ J, (1 : ℚ) / (q : ℚ)) :=
        mul_le_mul hA hJ (by norm_num) (by linarith)
  have hpow : ((1 : ℚ) / 120) ^ 18 ≤ ((∑ p ∈ A, (1 : ℚ) / (p : ℚ)) * (∑ q ∈ J, (1 : ℚ) / (q : ℚ))) ^ 18 :=
    pow_le_pow_left₀ (by norm_num) hprod 18
  calc (1 : ℚ) = ((120 ^ 18 : ℕ) : ℚ) * ((1 : ℚ) / 120) ^ 18 := by norm_num
    _ ≤ ((120 ^ 18 : ℕ) : ℚ) * ((∑ p ∈ A, (1 : ℚ) / (p : ℚ)) * (∑ q ∈ J, (1 : ℚ) / (q : ℚ))) ^ 18 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
