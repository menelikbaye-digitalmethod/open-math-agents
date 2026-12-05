import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R1.H1 via elementary
Mertens prime-reciprocal bounds over four ordered sub-bands of `(Q, Q^2]`.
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


private lemma band_recip_lb {Q r k : ℕ} (hr : 2 ^ 300 ≤ r) (hQr : Q ≤ 16 * r ^ 4)
    (hQpos : 1 ≤ Q) (hk : 1 ≤ k) :
    (24 : ℝ) / (25 * (4 + (k : ℝ)) + 1) ≤
      ∑ p ∈ (Ioc (Q * r ^ (k - 1)) (Q * r ^ k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hr2 : 2 ≤ r := le_trans (by decide) hr
  have hrpos : 1 ≤ r := by omega
  let A := Q * r ^ (k - 1)
  let B := Q * r ^ k
  have hA1 : 1 ≤ A := Nat.mul_pos hQpos (pow_pos (by omega) _)
  have hB1 : 1 ≤ B := Nat.mul_pos hQpos (pow_pos (by omega) _)
  have hAB : A ≤ B := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by omega) (by omega))
  have hlow := mertens_lower B hB1
  have hhigh := mertens_upper A hA1
  have hsplit : ∑ p ∈ (Icc 1 B).filter Nat.Prime, Real.log p / (p : ℝ) =
      (∑ p ∈ (Icc 1 A).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ)) := by
    have hdisj : Disjoint ((Icc 1 A).filter Nat.Prime) ((Ioc A B).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p hp1 hp2
      have h1 := (mem_Icc.mp (mem_filter.mp hp1).1).2
      have h2 := (mem_Ioc.mp (mem_filter.mp hp2).1).1
      omega
    have hunion : (Icc 1 A).filter Nat.Prime ∪ (Ioc A B).filter Nat.Prime =
        (Icc 1 B).filter Nat.Prime := by
      ext p
      simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans hAB⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p ≤ A
        · exact Or.inl ⟨⟨h1, h⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    rw [← sum_union hdisj, hunion]
  have hBeq : B = A * r := by
    dsimp [A, B]
    rw [mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]
  have hlog_diff : Real.log (B : ℝ) - Real.log (A : ℝ) = Real.log (r : ℝ) := by
    rw [hBeq, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring
  have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h1 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; simpa using h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h1 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h1, Real.log_pow]; norm_num
  have hlogr : 300 * Real.log 2 ≤ Real.log (r : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 300) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hr)
    rw [Real.log_pow] at h1; simpa using h1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogr_pos : (0 : ℝ) < Real.log (r : ℝ) := by linarith
  have hband_log : (24 / 25 : ℝ) * Real.log (r : ℝ) ≤
      ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ) := by
    linarith
  have hlogQ : Real.log (Q : ℝ) ≤ (4 + 1 / 25 : ℝ) * Real.log (r : ℝ) := by
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((16 : ℝ) * (r : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hQr)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [this, Real.log_pow]; norm_num
    push_cast at h1
    linarith
  have hlogB : Real.log (B : ℝ) ≤ (4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ) := by
    have : (B : ℝ) = (Q : ℝ) * (r : ℝ) ^ k := by dsimp [B]; push_cast; rfl
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith
  have hband_ub : ∑ p ∈ (Ioc A B).filter Nat.Prime, Real.log p / (p : ℝ) ≤
      ((4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ)) *
        (∑ p ∈ (Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum (fun p hp => ?_)
    have hple : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
    have hlogp : Real.log (p : ℝ) ≤ (4 + (k : ℝ) + 1 / 25 : ℝ) * Real.log (r : ℝ) :=
      (Real.log_le_log hppos hple).trans hlogB
    have hdiv := div_le_div_of_nonneg_right hlogp hppos.le
    simpa [div_eq_mul_inv, mul_assoc] using hdiv
  have hden_pos : (0 : ℝ) < 25 * (4 + (k : ℝ)) + 1 := by positivity
  rw [div_le_iff₀ hden_pos]
  nlinarith

private lemma pair_sum_ge_four_bands {P P1 P2 P3 P4 : Finset ℕ}
    (h1P : P1 ⊆ P) (h2P : P2 ⊆ P) (h3P : P3 ⊆ P) (h4P : P4 ⊆ P)
    (h12 : ∀ a ∈ P1, ∀ b ∈ P2, a < b)
    (h13 : ∀ a ∈ P1, ∀ b ∈ P3, a < b)
    (h14 : ∀ a ∈ P1, ∀ b ∈ P4, a < b)
    (h23 : ∀ a ∈ P2, ∀ b ∈ P3, a < b)
    (h24 : ∀ a ∈ P2, ∀ b ∈ P4, a < b)
    (h34 : ∀ a ∈ P3, ∀ b ∈ P4, a < b) :
    let s := fun S : Finset ℕ => ∑ a ∈ S, (1 : ℚ) / (a : ℚ)
    s P1 * (s P2 + s P3 + s P4) + s P2 * (s P3 + s P4) + s P3 * s P4 ≤
      ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
  intro s
  have hdisj12 : Disjoint P1 P2 := disjoint_left.mpr fun x h1 h2 => (h12 x h1 x h2).ne rfl
  have hdisj13 : Disjoint P1 P3 := disjoint_left.mpr fun x h1 h3 => (h13 x h1 x h3).ne rfl
  have hdisj14 : Disjoint P1 P4 := disjoint_left.mpr fun x h1 h4 => (h14 x h1 x h4).ne rfl
  have hdisj23 : Disjoint P2 P3 := disjoint_left.mpr fun x h2 h3 => (h23 x h2 x h3).ne rfl
  have hdisj24 : Disjoint P2 P4 := disjoint_left.mpr fun x h2 h4 => (h24 x h2 x h4).ne rfl
  have hdisj34 : Disjoint P3 P4 := disjoint_left.mpr fun x h3 h4 => (h34 x h3 x h4).ne rfl
  have hsub123 : P1 ∪ P2 ∪ P3 ⊆ P := union_subset (union_subset h1P h2P) h3P
  have houter : ∑ a ∈ P1 ∪ P2 ∪ P3, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) ≤
      ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) :=
    sum_le_sum_of_subset_of_nonneg hsub123 (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  have hsplit_outer : ∑ a ∈ P1 ∪ P2 ∪ P3, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) =
      (∑ a ∈ P1, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ))) +
      (∑ a ∈ P2, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ))) +
      (∑ a ∈ P3, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ))) := by
    rw [sum_union (disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩), sum_union hdisj12]
  have hterm1 : s P1 * (s P2 + s P3 + s P4) ≤
      ∑ a ∈ P1, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
    have hprod : s P1 * (s P2 + s P3 + s P4) =
        ∑ a ∈ P1, ∑ b ∈ P2 ∪ P3 ∪ P4, (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
      dsimp [s]
      rw [← sum_union hdisj23, ← sum_union (disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      ring
    rw [hprod]
    refine sum_le_sum (fun a ha => ?_)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    simp only [mem_filter]
    simp only [mem_union] at hb
    rcases hb with (hb2 | hb3) | hb4
    · exact ⟨h2P hb2, h12 a ha b hb2⟩
    · exact ⟨h3P hb3, h13 a ha b hb3⟩
    · exact ⟨h4P hb4, h14 a ha b hb4⟩
  have hterm2 : s P2 * (s P3 + s P4) ≤
      ∑ a ∈ P2, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
    have hprod : s P2 * (s P3 + s P4) =
        ∑ a ∈ P2, ∑ b ∈ P3 ∪ P4, (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
      dsimp [s]
      rw [← sum_union hdisj34, sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      ring
    rw [hprod]
    refine sum_le_sum (fun a ha => ?_)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    simp only [mem_filter]
    simp only [mem_union] at hb
    rcases hb with hb3 | hb4
    · exact ⟨h3P hb3, h23 a ha b hb3⟩
    · exact ⟨h4P hb4, h24 a ha b hb4⟩
  have hterm3 : s P3 * s P4 ≤
      ∑ a ∈ P3, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
    have hprod : s P3 * s P4 =
        ∑ a ∈ P3, ∑ b ∈ P4, (1 : ℚ) / ((a : ℚ) * (b : ℚ)) := by
      dsimp [s]
      rw [sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun b _ => ?_)
      ring
    rw [hprod]
    refine sum_le_sum (fun a ha => ?_)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro b hb
    simp only [mem_filter]
    exact ⟨h4P hb, h34 a ha b hb⟩
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1.H1 := by
  refine ⟨2 ^ 1200, ?_⟩
  intro Q hQ
  let r := Nat.sqrt (Nat.sqrt Q)
  have hQpos : 1 ≤ Q := le_trans (Nat.one_le_pow 1200 2 (by decide)) hQ
  have hr_ge : 2 ^ 300 ≤ r := by
    have h1 : 2 ^ 600 ≤ Nat.sqrt Q :=
      Nat.le_sqrt.mpr (by rw [← pow_add]; exact hQ)
    exact Nat.le_sqrt.mpr (by rw [← pow_add]; exact h1)
  have hr2 : 2 ≤ r := le_trans (by decide) hr_ge
  have hr4_le : r ^ 4 ≤ Q := by
    have h1 : r ^ 2 ≤ Nat.sqrt Q := by simpa [sq] using Nat.sqrt_le (Nat.sqrt Q)
    have h2 : (Nat.sqrt Q) ^ 2 ≤ Q := by simpa [sq] using Nat.sqrt_le Q
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt Q) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ Q := h2
  have hQr : Q ≤ 16 * r ^ 4 := by
    have h1 : Nat.sqrt Q < (r + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt Q)
    have h2 : Q < (Nat.sqrt Q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt Q
    have h3 : Nat.sqrt Q + 1 ≤ (r + 1) ^ 2 := h1
    have h4 : Q ≤ (r + 1) ^ 4 := by
      have := (Nat.le_of_lt h2).trans (Nat.pow_le_pow_left h3 2)
      simpa [show ((r + 1) ^ 2) ^ 2 = (r + 1) ^ 4 by ring] using this
    have h5 : r + 1 ≤ 2 * r := by omega
    calc Q ≤ (r + 1) ^ 4 := h4
      _ ≤ (2 * r) ^ 4 := Nat.pow_le_pow_left h5 4
      _ = 16 * r ^ 4 := by ring
  let P := (Ioc Q (Q ^ 2)).filter Nat.Prime
  let P1 := (Ioc Q (Q * r)).filter Nat.Prime
  let P2 := (Ioc (Q * r) (Q * r ^ 2)).filter Nat.Prime
  let P3 := (Ioc (Q * r ^ 2) (Q * r ^ 3)).filter Nat.Prime
  let P4 := (Ioc (Q * r ^ 3) (Q * r ^ 4)).filter Nat.Prime
  have hQr4 : Q * r ^ 4 ≤ Q ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left Q hr4_le
  have hQ_le_1 : Q ≤ Q * r := Nat.le_mul_of_pos_right Q (by omega)
  have h1_le_2 : Q * r ≤ Q * r ^ 2 := Nat.mul_le_mul_left Q (by rw [sq]; exact Nat.le_mul_of_pos_right r (by omega))
  have h2_le_3 : Q * r ^ 2 ≤ Q * r ^ 3 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by omega) (by decide))
  have h3_le_4 : Q * r ^ 3 ≤ Q * r ^ 4 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right (by omega) (by decide))
  have h1P : P1 ⊆ P := fun x hx => by
    simp only [P1, P, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.trans (h1_le_2.trans (h2_le_3.trans (h3_le_4.trans hQr4)))⟩, hx.2⟩
  have h2P : P2 ⊆ P := fun x hx => by
    simp only [P2, P, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨lt_of_le_of_lt hQ_le_1 hx.1.1, hx.1.2.trans (h2_le_3.trans (h3_le_4.trans hQr4))⟩, hx.2⟩
  have h3P : P3 ⊆ P := fun x hx => by
    simp only [P3, P, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨lt_of_le_of_lt (hQ_le_1.trans h1_le_2) hx.1.1, hx.1.2.trans (h3_le_4.trans hQr4)⟩, hx.2⟩
  have h4P : P4 ⊆ P := fun x hx => by
    simp only [P4, P, mem_filter, mem_Ioc] at hx ⊢
    exact ⟨⟨lt_of_le_of_lt (hQ_le_1.trans (h1_le_2.trans h2_le_3)) hx.1.1, hx.1.2.trans hQr4⟩, hx.2⟩
  have h12 : ∀ a ∈ P1, ∀ b ∈ P2, a < b := fun a ha b hb => by
    simp only [P1, P2, mem_filter, mem_Ioc] at ha hb; omega
  have h13 : ∀ a ∈ P1, ∀ b ∈ P3, a < b := fun a ha b hb => by
    simp only [P1, P3, mem_filter, mem_Ioc] at ha hb; omega
  have h14 : ∀ a ∈ P1, ∀ b ∈ P4, a < b := fun a ha b hb => by
    simp only [P1, P4, mem_filter, mem_Ioc] at ha hb; omega
  have h23 : ∀ a ∈ P2, ∀ b ∈ P3, a < b := fun a ha b hb => by
    simp only [P2, P3, mem_filter, mem_Ioc] at ha hb; omega
  have h24 : ∀ a ∈ P2, ∀ b ∈ P4, a < b := fun a ha b hb => by
    simp only [P2, P4, mem_filter, mem_Ioc] at ha hb; omega
  have h34 : ∀ a ∈ P3, ∀ b ∈ P4, a < b := fun a ha b hb => by
    simp only [P3, P4, mem_filter, mem_Ioc] at ha hb; omega
  have hq_cast (S : Finset ℕ) (c : ℚ) (h : (c : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) :
      c ≤ ∑ p ∈ S, (1 : ℚ) / (p : ℚ) := by
    have : (c : ℝ) ≤ ((∑ p ∈ S, (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) := by push_cast; exact h
    exact_mod_cast this
  have hs1 : (4 : ℚ) / 21 ≤ ∑ a ∈ P1, (1 : ℚ) / (a : ℚ) := by
    apply hq_cast
    have h := band_recip_lb (k := 1) hr_ge hQr hQpos (by decide)
    norm_num at h
    simpa [P1] using h
  have hs2 : (24 : ℚ) / 151 ≤ ∑ a ∈ P2, (1 : ℚ) / (a : ℚ) := by
    apply hq_cast
    have h := band_recip_lb (k := 2) hr_ge hQr hQpos (by decide)
    norm_num at h
    simpa [P2] using h
  have hs3 : (3 : ℚ) / 22 ≤ ∑ a ∈ P3, (1 : ℚ) / (a : ℚ) := by
    apply hq_cast
    have h := band_recip_lb (k := 3) hr_ge hQr hQpos (by decide)
    norm_num at h
    simpa [P3] using h
  have hs4 : (8 : ℚ) / 67 ≤ ∑ a ∈ P4, (1 : ℚ) / (a : ℚ) := by
    apply hq_cast
    have h := band_recip_lb (k := 4) hr_ge hQr hQpos (by decide)
    norm_num at h
    simpa [P4] using h
  have hpair := pair_sum_ge_four_bands h1P h2P h3P h4P h12 h13 h14 h23 h24 h34
  dsimp only at hpair
  change (1 : ℚ) ≤ 8 * ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / ((a : ℚ) * (b : ℚ))
  nlinarith
