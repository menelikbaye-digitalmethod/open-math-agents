import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R3
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R3.H1
(excluding a = 24, 28, 32 by exact 2-adic/3-adic/5-adic saturation and paired reciprocal mass bounds).
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private def c0 : ℚ := 17162 / 17161

private def partner (q : ℕ) : ℕ :=
  if q = 29 then 421
  else if q = 59 then 1741
  else if q = 61 then 1861
  else if q = 71 then 2521
  else if q = 79 then 3121
  else if q = 89 then 233
  else if q = 101 then 5101
  else if q = 109 then 457
  else 0

private def adjVal (q : ℕ) : ℚ :=
  if q = 41 then ((41 ^ 2 + 1 : ℚ) / 41 ^ 2) / c0
  else ((q ^ 2 + 1 : ℚ) / q ^ 2) * (((partner q) ^ 2 + 1 : ℚ) / (partner q) ^ 2) / (c0 ^ 2)

private lemma c0_pos : (0 : ℚ) < c0 := by norm_num [c0]

private lemma adjVal_pos (q : ℕ) (hq : q ∈ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ)) :
    (0 : ℚ) < adjVal q := by
  fin_cases hq <;> norm_num [adjVal, partner, c0]

private lemma adjVal_ge_one (q : ℕ) (hq : q ∈ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ)) :
    (1 : ℚ) ≤ adjVal q := by
  fin_cases hq <;> norm_num [adjVal, partner, c0]

private lemma prod_pf_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma q_prod_le {s : Finset ℕ} {f g : ℕ → ℚ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_cons_self a t)
    have ht_nonneg : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg (fun x hx => hf x (Finset.mem_cons_of_mem hx))
    have ht_le : ∏ x ∈ t, f x ≤ ∏ x ∈ t, g x :=
      ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
        (fun x hx => hfg x (Finset.mem_cons_of_mem hx))
    exact mul_le_mul hga ht_le ht_nonneg (hfa.trans hga)

private lemma partner_prime_and_dvd {q : ℕ}
    (hq : q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ)) :
    (partner q).Prime ∧ partner q ∣ 1 + q ^ 2 ∧ 233 ≤ partner q := by
  fin_cases hq
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩
  · exact ⟨by norm_num [partner], by decide, by decide⟩

private lemma small_valid_primes (q : ℕ) (hq_p : q.Prime) (hq_lt : q < 131)
    (hq_ge : 5 ≤ q) (hq_notS : q ∉ ({5, 7, 11, 13, 17, 19, 23, 31, 37} : Finset ℕ))
    (hq_not5 : ¬ 5 ∣ 1 + q ^ 2) :
    q ∈ ({29, 41, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ) := by
  have hdec : ∀ x < 131, (Nat.Prime x ∧ 5 ≤ x ∧
      x ∉ ({5, 7, 11, 13, 17, 19, 23, 31, 37} : Finset ℕ) ∧ ¬ 5 ∣ 1 + x ^ 2) →
      x ∈ ({29, 41, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ) := by decide +kernel
  exact hdec q hq_lt ⟨hq_p, hq_ge, hq_notS, hq_not5⟩

private lemma prime_ge_29_of_not_S (q : ℕ) (hq_p : q.Prime) (hq_ge : 5 ≤ q)
    (hq_notS : q ∉ ({5, 7, 11, 13, 17, 19, 23, 31, 37} : Finset ℕ)) :
    29 ≤ q := by
  by_contra hlt
  have hdec : ∀ x < 29, ¬ (Nat.Prime x ∧ 5 ≤ x ∧
      x ∉ ({5, 7, 11, 13, 17, 19, 23, 31, 37} : Finset ℕ)) := by decide
  exact hdec q (by omega) ⟨hq_p, hq_ge, hq_notS⟩

private lemma partner_inj_P8 {x y : ℕ}
    (hx : x ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ))
    (hy : y ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ))
    (heq : partner x = partner y) : x = y := by
  fin_cases hx <;> fin_cases hy <;> simp_all [partner]

private lemma adjVal_pair_ge_min {x y : ℕ}
    (hx : x ∈ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ))
    (hy : y ∈ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ))
    (hxy : x ≠ y) : adjVal 79 * adjVal 89 ≤ adjVal x * adjVal y := by
  fin_cases hx <;> fin_cases hy <;> first | contradiction | norm_num [adjVal, partner, c0]

private lemma mem_P8_of_mem_9_ne41 {q : ℕ}
    (hq : q ∈ ({29, 41, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ)) (h41 : q ≠ 41) :
    q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ) := by
  fin_cases hq <;> first | contradiction | decide

private lemma mem_P8_of_mem_U_ne41 {q : ℕ}
    (hq : q ∈ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ)) (h41 : q ≠ 41) :
    q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ) := by
  fin_cases hq <;> first | contradiction | decide

private lemma adjVal_P8_nonneg {q : ℕ}
    (hq : q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ)) : 0 ≤ adjVal q := by
  fin_cases hq <;> norm_num [adjVal, partner, c0]

private lemma adjVal_101_109_le1 {q : ℕ}
    (hq : q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ))
    (hnotU : q ∉ ({29, 41, 59, 61, 71, 79, 89} : Finset ℕ)) : adjVal q ≤ 1 := by
  fin_cases hq <;> first | (exfalso; exact hnotU (by decide)) | norm_num [adjVal, partner, c0]

private lemma num_bound_24 :
    ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) *
      c0 ^ 4 * (adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89) < 2 := by
  norm_num [adjVal, partner, c0]

private lemma num_bound_28 :
    ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) *
      c0 ^ 8 * (adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89) < 2 := by
  norm_num [adjVal, partner, c0]

private lemma num_bound_32 :
    ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) *
      c0 ^ 12 * (((adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89) / (adjVal 79 * adjVal 89)) *
        ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) * (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0))) < 2 := by
  norm_num [adjVal, partner, c0]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R3.H1 := by
  intro n hn h24 hv3 h61 h4 hSupp
  have hpos : 0 < n := hn.2
  have hne0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := prod_pf_pow_eq_self hne0
  set a := padicValNat 2 n
  have ha_eq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  set S : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 31, 37}
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hne0).mpr (by omega), hne0⟩
  have h3mem : 3 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hne0).mpr (by omega), hne0⟩
  have hSsub : S ⊆ n.primeFactors := by
    intro p hp
    have hps := (hSupp p).mpr hp
    exact Nat.mem_primeFactors.mpr
      ⟨hps.1, (hps.1.dvd_iff_one_le_factorization hne0).mpr (by omega), hne0⟩
  set B : Finset ℕ := insert 2 (insert 3 S)
  set R : Finset ℕ := n.primeFactors \ B
  have hBsub : B ⊆ n.primeFactors := by
    intro p hp
    simp only [B, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hpS
    · exact h2mem
    · exact h3mem
    · exact hSsub hpS
  have hRspec : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ 2 ≤ n.factorization q ∧ q ∉ S := by
    intro q hq
    obtain ⟨hq_pf, hq_notB⟩ := Finset.mem_sdiff.mp hq
    have hq_p := Nat.prime_of_mem_primeFactors hq_pf
    have hq_ne2 : q ≠ 2 := fun h => hq_notB (by simp [B, h])
    have hq_ne3 : q ≠ 3 := fun h => hq_notB (by simp [B, h])
    have hq_notS : q ∉ S := fun h => hq_notB (by simp [B, h])
    have hq_ge5 : 5 ≤ q := by
      have := hq_p.two_le
      have : q ≠ 4 := fun h => by rw [h] at hq_p; norm_num at hq_p
      omega
    have hge1 : 1 ≤ n.factorization q :=
      (hq_p.dvd_iff_one_le_factorization hne0).mp (Nat.dvd_of_mem_primeFactors hq_pf)
    have hne1 : n.factorization q ≠ 1 := fun h1 => hq_notS ((hSupp q).mp ⟨hq_p, hq_ge5, h1⟩)
    exact ⟨hq_p, hq_ge5, by omega, hq_notS⟩
  have hS_fac1 : ∀ p ∈ S, n.factorization p = 1 := fun p hp => ((hSupp p).mpr hp).2.2
  have hpf_eq : n.primeFactors = B ∪ R := (Finset.union_sdiff_of_subset hBsub).symm
  have hdisjBR : Disjoint B R := Finset.disjoint_sdiff
  have h2not3S : 2 ∉ insert 3 S := by decide
  have h3notS : 3 ∉ S := by decide
  have hB_prod : ∏ p ∈ B, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * (1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) := by
    simp only [B]
    rw [Finset.prod_insert h2not3S, Finset.prod_insert h3notS, ha_eq, hv3]
    have hS1 : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp; rw [hS_fac1 p hp, pow_one, add_comm]
    rw [hS1, mul_assoc]
  have hB_self : ∏ p ∈ B, p ^ n.factorization p = 2 ^ a * 3 ^ 5 * ∏ p ∈ S, p := by
    simp only [B]
    rw [Finset.prod_insert h2not3S, Finset.prod_insert h3notS, ha_eq, hv3]
    have hS0 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
      apply Finset.prod_congr rfl
      intro p hp; rw [hS_fac1 p hp, pow_one]
    rw [hS0, mul_assoc]
  have h2n_split :
      (1 + 2 ^ a) * (1 + 3 ^ 5) * (∏ p ∈ S, (p + 1)) *
        (∏ q ∈ R, (1 + q ^ n.factorization q)) = 2 * n := by
    rw [← hprod, hpf_eq, Finset.prod_union hdisjBR, hB_prod]
  have hn_split :
      2 ^ a * 3 ^ 5 * (∏ p ∈ S, p) * (∏ q ∈ R, q ^ n.factorization q) = n := by
    calc 2 ^ a * 3 ^ 5 * (∏ p ∈ S, p) * (∏ q ∈ R, q ^ n.factorization q)
        = (∏ p ∈ B, p ^ n.factorization p) * (∏ q ∈ R, q ^ n.factorization q) := by rw [hB_self]
      _ = ∏ p ∈ B ∪ R, p ^ n.factorization p := (Finset.prod_union hdisjBR).symm
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [← hpf_eq]
      _ = n := hself
  -- 2-adic count: R.card + 21 <= a + 1, so R.card <= a - 20
  have hR_card : R.card + 20 ≤ a := by
    have h2_each : ∀ q ∈ R, 2 ∣ 1 + q ^ n.factorization q := by
      intro q hq
      have hq_p := (hRspec q hq).1
      have hq_ne2 : q ≠ 2 := by have := (hRspec q hq).2.1; omega
      obtain ⟨m, hm⟩ := (hq_p.odd_of_ne_two hq_ne2).pow (n := n.factorization q)
      exact ⟨m + 1, by omega⟩
    have h2R : 2 ^ R.card ∣ ∏ q ∈ R, (1 + q ^ n.factorization q) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ h2_each
    have h2base : 2 ^ 21 ∣ (1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) := by decide
    have h2all : 2 ^ (21 + R.card) ∣ 2 * n := by
      rw [pow_add, ← h2n_split]
      have hmul := mul_dvd_mul h2base h2R
      have : (1 + 2 ^ a) * (1 + 3 ^ 5) * (∏ p ∈ S, (p + 1)) *
          ∏ q ∈ R, (1 + q ^ n.factorization q) =
          (1 + 2 ^ a) * (((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1)) *
            ∏ q ∈ R, (1 + q ^ n.factorization q)) := by ring
      rw [this]
      exact hmul.trans (dvd_mul_left _ _)
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2all
    rw [Nat.factorization_mul (by norm_num) hne0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, ha_eq] at hle
    omega
  -- 5-adic saturation: no q in R can have 5 | 1 + q ^ e
  have hno5 : ∀ q ∈ R, ¬ 5 ∣ 1 + q ^ n.factorization q := by
    intro q hq h5q
    have h5S : 5 ∣ ∏ p ∈ S, (p + 1) := by decide
    have h5R : 5 ∣ ∏ r ∈ R, (1 + r ^ n.factorization r) :=
      h5q.trans (Finset.dvd_prod_of_mem _ hq)
    have h25 : 5 ^ 2 ∣ 2 * n := by
      rw [← h2n_split, sq]
      have hmul := mul_dvd_mul h5S h5R
      have : (1 + 2 ^ a) * (1 + 3 ^ 5) * (∏ p ∈ S, (p + 1)) *
          ∏ r ∈ R, (1 + r ^ n.factorization r) =
          ((1 + 2 ^ a) * (1 + 3 ^ 5)) * ((∏ p ∈ S, (p + 1)) *
            ∏ r ∈ R, (1 + r ^ n.factorization r)) := by ring
      rw [this]
      exact hmul.trans (dvd_mul_left _ _)
    have hle := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity)).mp h25
    rw [Nat.factorization_mul (by norm_num) hne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add,
      hS_fac1 5 (by decide)] at hle
    omega
  -- Membership of any prime >= 233 dividing 2 * n implies membership in R
  have hmemR_of_large : ∀ r : ℕ, r.Prime → 233 ≤ r → r ∣ 2 * n → r ∈ R := by
    intro r hr_p hr233 hr_2n
    have hr_n : r ∣ n := ((Nat.coprime_primes hr_p Nat.prime_two).mpr (by omega)).dvd_mul_left.mp hr_2n
    have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_p, hr_n, hne0⟩
    have hr_notB : r ∉ B := by
      intro hmem
      simp only [B, S, Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    exact Finset.mem_sdiff.mpr ⟨hr_pf, hr_notB⟩
  -- For any paired prime q with q in R and e_q = 2, partner q is in R
  have hpartner_mem : ∀ q ∈ ({29, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ),
      q ∈ R → n.factorization q = 2 → partner q ∈ R := by
    intro q hq hqR he2
    obtain ⟨hp_p, hp_dvd, hp_ge⟩ := partner_prime_and_dvd hq
    have hq_dvd_2n : 1 + q ^ 2 ∣ 2 * n := by
      have hrew : 1 + q ^ 2 = 1 + q ^ n.factorization q := by rw [he2]
      rw [hrew, ← h2n_split]
      exact (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hqR).trans (dvd_mul_left _ _)
    exact hmemR_of_large (partner q) hp_p hp_ge (hp_dvd.trans hq_dvd_2n)
  -- Rational weight function w q = (1 + 1 / q^e) / c0
  let w : ℕ → ℚ := fun q => ((1 + q ^ n.factorization q : ℚ) / (q ^ n.factorization q : ℚ)) / c0
  have hw_pos : ∀ q ∈ R, 0 < w q := by
    intro q hq
    have hq_pos : (0 : ℚ) < (q ^ n.factorization q : ℚ) := by
      exact_mod_cast pow_pos (hRspec q hq).1.pos _
    have h1_pos : (0 : ℚ) < 1 + (q ^ n.factorization q : ℚ) := by linarith
    exact div_pos (div_pos h1_pos hq_pos) c0_pos
  have hw_le_sq : ∀ q ∈ R, w q ≤ ((q ^ 2 + 1 : ℚ) / (q ^ 2 : ℚ)) / c0 := by
    intro q hq
    have hq_p := (hRspec q hq).1
    have hge2 := (hRspec q hq).2.2.1
    have hpow_le : (q ^ 2 : ℚ) ≤ (q ^ n.factorization q : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hq_p.pos hge2
    have hq2_pos : (0 : ℚ) < (q ^ 2 : ℚ) := by exact_mod_cast pow_pos hq_p.pos 2
    have hqe_pos : (0 : ℚ) < (q ^ n.factorization q : ℚ) := lt_of_lt_of_le hq2_pos hpow_le
    apply div_le_div_of_nonneg_right _ c0_pos.le
    rw [div_le_div_iff₀ hqe_pos hq2_pos]
    nlinarith
  -- If q in R is not an e=2 member of {29, 41, 59, 61, 71, 79, 89, 101, 109}, then w q <= 1
  have hw_le_one : ∀ q ∈ R,
      ¬ (q ∈ ({29, 41, 59, 61, 71, 79, 89, 101, 109} : Finset ℕ) ∧ n.factorization q = 2) →
      w q ≤ 1 := by
    intro q hq hnot
    obtain ⟨hq_p, hq_ge5, hq_ge2, hq_notS⟩ := hRspec q hq
    have hq_ge29 : 29 ≤ q := prime_ge_29_of_not_S q hq_p hq_ge5 hq_notS
    have hpow_big : (17161 : ℚ) ≤ (q ^ n.factorization q : ℚ) := by
      by_cases he2 : n.factorization q = 2
      · have hq_ge131 : 131 ≤ q := by
          by_contra hlt
          have hmem := small_valid_primes q hq_p (by omega) hq_ge5 hq_notS
            (by rw [← he2]; exact hno5 q hq)
          exact hnot ⟨hmem, he2⟩
        have hnat : 17161 ≤ q ^ 2 := by nlinarith
        rw [he2]
        exact_mod_cast hnat
      · have hge3 : 3 ≤ n.factorization q := by omega
        have hnat : 17161 ≤ q ^ n.factorization q :=
          calc 17161 ≤ 29 ^ 3 := by norm_num
            _ ≤ q ^ 3 := Nat.pow_le_pow_left hq_ge29 3
            _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hq_p.pos hge3
        exact_mod_cast hnat
    have hqe_pos : (0 : ℚ) < (q ^ n.factorization q : ℚ) := by linarith
    rw [div_le_one c0_pos]
    unfold c0
    rw [div_le_div_iff₀ hqe_pos (by norm_num : (0 : ℚ) < 17161)]
    linarith
  -- Rational balance equation: 2 = (1+1/2^a) * (244/243) * prod_S ((p+1)/p) * c0^R.card * prod_R w
  have hbal_rat :
      (2 : ℚ) = ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
        c0 ^ R.card * ∏ q ∈ R, w q := by
    have hnum_val : ((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) : ℕ) = 2 ^ 21 * 3 ^ 5 * 5 * 7 * 19 * 61 * 1 / 1 := by
      decide
    have hS_num : (((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) : ℕ) : ℚ) /
        ((3 ^ 5 * ∏ p ∈ S, p : ℕ) : ℚ) = 127926272 / 64132211 := by
      norm_num [S]
    have h2n_q :
        (1 + (2 : ℚ) ^ a) * (((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) : ℕ) : ℚ) *
          (∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q)) = (2 : ℚ) * (n : ℚ) := by
      have hcast : (((1 + 2 ^ a) * ((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1)) *
          ∏ q ∈ R, (1 + q ^ n.factorization q) : ℕ) : ℚ) = (2 * n : ℚ) := by
        exact_mod_cast (by linarith [h2n_split] :
          (1 + 2 ^ a) * ((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1)) *
            ∏ q ∈ R, (1 + q ^ n.factorization q) = 2 * n)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_prod,
        Nat.cast_ofNat] at hcast
      push_cast
      linarith
    have hn_q :
        (2 : ℚ) ^ a * ((3 ^ 5 * ∏ p ∈ S, p : ℕ) : ℚ) *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q) = (n : ℚ) := by
      have hcast : ((2 ^ a * (3 ^ 5 * ∏ p ∈ S, p) *
          ∏ q ∈ R, q ^ n.factorization q : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast (by linarith [hn_split] :
          2 ^ a * (3 ^ 5 * ∏ p ∈ S, p) * ∏ q ∈ R, q ^ n.factorization q = n)
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] at hcast
      push_cast
      linarith
    have hprod_w : c0 ^ R.card * ∏ q ∈ R, w q =
        (∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q)) /
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q) := by
      have hc0_prod : c0 ^ R.card = ∏ _q ∈ R, c0 := (Finset.prod_const c0).symm
      rw [hc0_prod, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro q _
      dsimp only [w]
      field_simp [c0_pos.ne']
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hne0
    rw [mul_assoc _ (c0 ^ R.card), hprod_w, ← hS_num]
    have hdiv : ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) *
        ((((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) : ℕ) : ℚ) / ((3 ^ 5 * ∏ p ∈ S, p : ℕ) : ℚ)) *
        ((∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q)) / (∏ q ∈ R, (q : ℚ) ^ n.factorization q)) =
        ((1 + (2 : ℚ) ^ a) * (((1 + 3 ^ 5) * ∏ p ∈ S, (p + 1) : ℕ) : ℚ) *
          (∏ q ∈ R, (1 + (q : ℚ) ^ n.factorization q))) /
        ((2 : ℚ) ^ a * ((3 ^ 5 * ∏ p ∈ S, p : ℕ) : ℚ) *
          (∏ q ∈ R, (q : ℚ) ^ n.factorization q)) := by
      ring
    rw [hdiv, h2n_q, hn_q]
    field_simp [hn_ne]
  -- Now bound prod_{q in R} w q by partitioning out active pairs + 41
  set U : Finset ℕ := {29, 41, 59, 61, 71, 79, 89}
  set P8 : Finset ℕ := {29, 59, 61, 71, 79, 89, 101, 109}
  set A8 : Finset ℕ := P8.filter (fun q => q ∈ R ∧ n.factorization q = 2)
  set A : Finset ℕ := U.filter (fun q => q ∈ R ∧ n.factorization q = 2)
  have hpair_prod_le : ∀ q ∈ A8, w q * w (partner q) ≤ adjVal q := by
    intro q hq
    have hqP8 := (Finset.mem_filter.mp hq).1
    have hqR := (Finset.mem_filter.mp hq).2.1
    have hqe2 := (Finset.mem_filter.mp hq).2.2
    have hfqR := hpartner_mem q hqP8 hqR hqe2
    have h1 := hw_le_sq q hqR
    have h2 := hw_le_sq (partner q) hfqR
    have hq_ne41 : q ≠ 41 := by fin_cases hqP8 <;> decide
    have hmul := mul_le_mul h1 h2 (hw_pos _ hfqR).le ((hw_pos _ hqR).le.trans h1)
    have hrew :
        (((q ^ 2 + 1 : ℚ) / (q ^ 2 : ℚ)) / c0) *
          ((((partner q) ^ 2 + 1 : ℚ) / ((partner q) ^ 2 : ℚ)) / c0) = adjVal q := by
      simp only [adjVal, if_neg hq_ne41]
      ring
    rwa [hrew] at hmul
  have hA8_partner_disj : Disjoint A8 (A8.image partner) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxP8 : x ∈ P8 := (Finset.mem_filter.mp hx1).1
    obtain ⟨y, hyA8, hy_eq⟩ := Finset.mem_image.mp hx2
    have hyP8 : y ∈ P8 := (Finset.mem_filter.mp hyA8).1
    have hge := (partner_prime_and_dvd hyP8).2.2
    have hlt : x < 233 := by fin_cases hxP8 <;> decide
    omega
  have h41_not_pairs : 41 ∉ A8 ∪ A8.image partner := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have hP8 : 41 ∈ P8 := (Finset.mem_filter.mp h1).1
      exact absurd hP8 (by decide)
    · obtain ⟨y, hyA8, hy_eq⟩ := Finset.mem_image.mp h2
      have hge := (partner_prime_and_dvd (Finset.mem_filter.mp hyA8).1).2.2
      omega
  have hpartner_inj : Set.InjOn partner (A8 : Set ℕ) := by
    intro x hx y hy hxy
    exact partner_inj_P8 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  -- Split R into (pairs + optional 41) and rest, and bound prod_R w <= (prod_A adjVal) * (prod_{F_extra} w)
  have hmain_bound : ∀ F_extra : Finset ℕ, F_extra ⊆ R →
      Disjoint F_extra (A8 ∪ A8.image partner ∪ (if 41 ∈ R ∧ n.factorization 41 = 2 then {41} else ∅)) →
      ∏ q ∈ R, w q ≤ (∏ q ∈ A, adjVal q) * ∏ q ∈ F_extra, w q := by
    intro F_extra hFsub hFdisj
    set S41 : Finset ℕ := if 41 ∈ R ∧ n.factorization 41 = 2 then {41} else ∅
    set Core : Finset ℕ := A8 ∪ A8.image partner ∪ S41
    have hCore_sub : Core ⊆ R := by
      intro x hx
      rcases Finset.mem_union.mp hx with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_filter.mp h1).2.1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
          exact hpartner_mem y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.1
            (Finset.mem_filter.mp hy).2.2
      · dsimp only [S41] at h3
        split_ifs at h3 with h41
        · rw [Finset.mem_singleton.mp h3]; exact h41.1
        · exact absurd h3 (Finset.notMem_empty x)
    have hCF_sub : Core ∪ F_extra ⊆ R := Finset.union_subset hCore_sub hFsub
    have hR_split : ∏ q ∈ R, w q = (∏ q ∈ Core ∪ F_extra, w q) * ∏ q ∈ R \ (Core ∪ F_extra), w q := by
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hCF_sub]
    have hrest_le1 : ∏ q ∈ R \ (Core ∪ F_extra), w q ≤ 1 := by
      calc ∏ q ∈ R \ (Core ∪ F_extra), w q
          ≤ ∏ _q ∈ R \ (Core ∪ F_extra), (1 : ℚ) := by
            apply q_prod_le
            · intro q hq; exact (hw_pos q (Finset.mem_sdiff.mp hq).1).le
            · intro q hq
              obtain ⟨hqR, hqNot⟩ := Finset.mem_sdiff.mp hq
              apply hw_le_one q hqR
              rintro ⟨hq9, hqe2⟩
              apply hqNot
              apply Finset.mem_union_left
              by_cases h41 : q = 41
              · subst h41
                apply Finset.mem_union_right
                simp [S41, hqR, hqe2]
              · apply Finset.mem_union_left
                apply Finset.mem_union_left
                exact Finset.mem_filter.mpr ⟨mem_P8_of_mem_9_ne41 hq9 h41, hqR, hqe2⟩
        _ = 1 := by simp
    have hCore_prod_le : ∏ q ∈ Core, w q ≤ ∏ q ∈ A, adjVal q := by
      have hdisj_S41 : Disjoint (A8 ∪ A8.image partner) S41 := by
        dsimp only [S41]
        split_ifs
        · exact Finset.disjoint_singleton_right.mpr h41_not_pairs
        · exact Finset.disjoint_empty_right _
      have hCore_eq : ∏ q ∈ Core, w q =
          (∏ q ∈ A8, (w q * w (partner q))) * ∏ q ∈ S41, w q := by
        dsimp only [Core]
        rw [Finset.prod_union hdisj_S41, Finset.prod_union hA8_partner_disj,
          Finset.prod_image hpartner_inj, Finset.prod_mul_distrib]
      have hA8_le : ∏ q ∈ A8, (w q * w (partner q)) ≤ ∏ q ∈ A8, adjVal q := by
        apply q_prod_le
        · intro q hq
          have hqR := (Finset.mem_filter.mp hq).2.1
          have hfqR := hpartner_mem q (Finset.mem_filter.mp hq).1 hqR (Finset.mem_filter.mp hq).2.2
          exact mul_nonneg (hw_pos _ hqR).le (hw_pos _ hfqR).le
        · exact hpair_prod_le
      have hA8_split : ∏ q ∈ A8, adjVal q ≤ ∏ q ∈ A.erase 41, adjVal q := by
        have hsub : A.erase 41 ⊆ A8 := by
          intro q hq
          obtain ⟨hq41, hqA⟩ := Finset.mem_erase.mp hq
          obtain ⟨hqU, hqR, hqe2⟩ := Finset.mem_filter.mp hqA
          exact Finset.mem_filter.mpr ⟨mem_P8_of_mem_U_ne41 hqU hq41, hqR, hqe2⟩
        rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
        have hsdiff_le1 : ∏ q ∈ A8 \ A.erase 41, adjVal q ≤ 1 := by
          calc ∏ q ∈ A8 \ A.erase 41, adjVal q
              ≤ ∏ _q ∈ A8 \ A.erase 41, (1 : ℚ) := by
                apply q_prod_le
                · intro q hq
                  exact adjVal_P8_nonneg (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
                · intro q hq
                  obtain ⟨hqA8, hqNot⟩ := Finset.mem_sdiff.mp hq
                  obtain ⟨hqP8, hqR, hqe2⟩ := Finset.mem_filter.mp hqA8
                  have hqNotU : q ∉ U := by
                    intro hqU
                    have hqne41 : q ≠ 41 := by
                      rintro rfl
                      exact absurd hqP8 (by decide)
                    exact hqNot (Finset.mem_erase.mpr ⟨hqne41, Finset.mem_filter.mpr ⟨hqU, hqR, hqe2⟩⟩)
                  exact adjVal_101_109_le1 hqP8 hqNotU
            _ = 1 := by simp
        have hnonneg : 0 ≤ ∏ q ∈ A.erase 41, adjVal q :=
          Finset.prod_nonneg (fun q hq =>
            (adjVal_pos q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1).le)
        calc (∏ q ∈ A.erase 41, adjVal q) * ∏ q ∈ A8 \ A.erase 41, adjVal q
            ≤ (∏ q ∈ A.erase 41, adjVal q) * 1 := mul_le_mul_of_nonneg_left hsdiff_le1 hnonneg
          _ = ∏ q ∈ A.erase 41, adjVal q := mul_one _
      have hS41_le : (∏ q ∈ A.erase 41, adjVal q) * ∏ q ∈ S41, w q ≤ ∏ q ∈ A, adjVal q := by
        dsimp only [S41]
        by_cases h41 : 41 ∈ R ∧ n.factorization 41 = 2
        · rw [if_pos h41, Finset.prod_singleton]
          have h41A : 41 ∈ A := Finset.mem_filter.mpr ⟨by decide, h41.1, h41.2⟩
          have hw41 : w 41 ≤ adjVal 41 := by
            have := hw_le_sq 41 h41.1
            simpa [adjVal] using this
          have hnn : 0 ≤ ∏ q ∈ A.erase 41, adjVal q :=
            Finset.prod_nonneg (fun q hq =>
              (adjVal_pos q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1).le)
          calc (∏ q ∈ A.erase 41, adjVal q) * w 41
              ≤ (∏ q ∈ A.erase 41, adjVal q) * adjVal 41 := mul_le_mul_of_nonneg_left hw41 hnn
            _ = adjVal 41 * ∏ q ∈ A.erase 41, adjVal q := mul_comm _ _
            _ = ∏ q ∈ A, adjVal q := Finset.mul_prod_erase A adjVal h41A
        · rw [if_neg h41, Finset.prod_empty, mul_one]
          have h41nA : 41 ∉ A := fun h => h41 (Finset.mem_filter.mp h).2
          rw [Finset.erase_eq_of_notMem h41nA]
      have hS41_nn : 0 ≤ ∏ q ∈ S41, w q :=
        Finset.prod_nonneg (fun q hq => (hw_pos q (hCore_sub (Finset.mem_union_right _ hq))).le)
      rw [hCore_eq]
      exact (mul_le_mul_of_nonneg_right (hA8_le.trans hA8_split) hS41_nn).trans hS41_le
    have hCF_nn : 0 ≤ ∏ q ∈ Core ∪ F_extra, w q :=
      Finset.prod_nonneg (fun q hq => (hw_pos q (hCF_sub hq)).le)
    have hF_nn : 0 ≤ ∏ q ∈ F_extra, w q :=
      Finset.prod_nonneg (fun q hq => (hw_pos q (hFsub hq)).le)
    rw [hR_split]
    calc (∏ q ∈ Core ∪ F_extra, w q) * ∏ q ∈ R \ (Core ∪ F_extra), w q
        ≤ (∏ q ∈ Core ∪ F_extra, w q) * 1 := mul_le_mul_of_nonneg_left hrest_le1 hCF_nn
      _ = (∏ q ∈ Core, w q) * ∏ q ∈ F_extra, w q := by
          rw [mul_one, Finset.prod_union hFdisj.symm]
      _ ≤ (∏ q ∈ A, adjVal q) * ∏ q ∈ F_extra, w q :=
          mul_le_mul_of_nonneg_right hCore_prod_le hF_nn
  -- Full U adjustment upper bound for a = 24 and a = 28
  have hA_le_U : ∏ q ∈ A, adjVal q ≤ ∏ q ∈ U, adjVal q := by
    have hsub : A ⊆ U := Finset.filter_subset _ U
    rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
    have h1 : (1 : ℚ) ≤ ∏ q ∈ U \ A, adjVal q := by
      rw [← Finset.prod_const_one]
      exact q_prod_le (fun _ _ => by norm_num)
        (fun q hq => adjVal_ge_one q (Finset.mem_sdiff.mp hq).1)
    have hnn : 0 ≤ ∏ q ∈ A, adjVal q :=
      Finset.prod_nonneg (fun q hq => (adjVal_pos q (Finset.mem_filter.mp hq).1).le)
    nlinarith
  have hc0_ge1 : (1 : ℚ) ≤ c0 := by norm_num [c0]
  -- Case split on a < 36 -> a = 24, 28, or 32
  by_contra hlt36
  have ha_cases : a = 24 ∨ a = 28 ∨ a = 32 := by
    obtain ⟨k, hk⟩ := h4
    omega
  rcases ha_cases with ha24 | ha28 | ha32
  · have hRle4 : R.card ≤ 4 := by omega
    have hprod_le := hmain_bound ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    rw [Finset.prod_empty, mul_one] at hprod_le
    have hpow_le : c0 ^ R.card ≤ c0 ^ 4 := pow_le_pow_right₀ hc0_ge1 hRle4
    have hU_val : ∏ q ∈ U, adjVal q = adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89 := by
      simp [U, Finset.prod_insert, mul_assoc]
    have hbound :
        ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q < 2 := by
      have h1 : ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q ≤
          ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) *
          c0 ^ 4 * ∏ q ∈ U, adjVal q := by
        rw [ha24]
        have hpos1 : (0 : ℚ) ≤ ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) := by positivity
        have hnn_w : 0 ≤ ∏ q ∈ R, w q := Finset.prod_nonneg (fun q hq => (hw_pos q hq).le)
        have hnn_c : 0 ≤ c0 ^ R.card := pow_nonneg c0_pos.le _
        have hstep1 : c0 ^ R.card * ∏ q ∈ R, w q ≤ c0 ^ 4 * ∏ q ∈ U, adjVal q :=
          mul_le_mul hpow_le (hprod_le.trans hA_le_U) hnn_w (pow_nonneg c0_pos.le _)
        calc ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) *
              c0 ^ R.card * ∏ q ∈ R, w q
            = (((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ R.card * ∏ q ∈ R, w q) := by ring
          _ ≤ (((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ 4 * ∏ q ∈ U, adjVal q) := mul_le_mul_of_nonneg_left hstep1 hpos1
          _ = ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) *
              c0 ^ 4 * ∏ q ∈ U, adjVal q := by ring
      have hnum : ((1 + (2 : ℚ) ^ 24) / (2 : ℚ) ^ 24) * (127926272 / 64132211 : ℚ) *
          c0 ^ 4 * ∏ q ∈ U, adjVal q < 2 := by
        rw [hU_val]; exact num_bound_24
      linarith
    linarith
  · have hRle8 : R.card ≤ 8 := by omega
    have hprod_le := hmain_bound ∅ (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    rw [Finset.prod_empty, mul_one] at hprod_le
    have hpow_le : c0 ^ R.card ≤ c0 ^ 8 := pow_le_pow_right₀ hc0_ge1 hRle8
    have hU_val : ∏ q ∈ U, adjVal q = adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89 := by
      simp [U, Finset.prod_insert, mul_assoc]
    have hbound :
        ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q < 2 := by
      have h1 : ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q ≤
          ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) *
          c0 ^ 8 * ∏ q ∈ U, adjVal q := by
        rw [ha28]
        have hpos1 : (0 : ℚ) ≤ ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) := by positivity
        have hnn_w : 0 ≤ ∏ q ∈ R, w q := Finset.prod_nonneg (fun q hq => (hw_pos q hq).le)
        have hstep1 : c0 ^ R.card * ∏ q ∈ R, w q ≤ c0 ^ 8 * ∏ q ∈ U, adjVal q :=
          mul_le_mul hpow_le (hprod_le.trans hA_le_U) hnn_w (pow_nonneg c0_pos.le _)
        calc ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) *
              c0 ^ R.card * ∏ q ∈ R, w q
            = (((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ R.card * ∏ q ∈ R, w q) := by ring
          _ ≤ (((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ 8 * ∏ q ∈ U, adjVal q) := mul_le_mul_of_nonneg_left hstep1 hpos1
          _ = ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) *
              c0 ^ 8 * ∏ q ∈ U, adjVal q := by ring
      have hnum : ((1 + (2 : ℚ) ^ 28) / (2 : ℚ) ^ 28) * (127926272 / 64132211 : ℚ) *
          c0 ^ 8 * ∏ q ∈ U, adjVal q < 2 := by
        rw [hU_val]; exact num_bound_28
      linarith
    linarith
  · -- a = 32: 2^32 + 1 = 641 * 6700417 forces 641, 6700417 in R
    have hRle12 : R.card ≤ 12 := by omega
    have h232_dvd : 1 + 2 ^ 32 ∣ 2 * n := by
      rw [← ha32, ← h2n_split]
      exact (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have h641_p : Nat.Prime 641 := by norm_num
    have h6700417_p : Nat.Prime 6700417 := by norm_num
    have h641_R : 641 ∈ R := hmemR_of_large 641 h641_p (by decide) ((by decide : 641 ∣ 1 + 2 ^ 32).trans h232_dvd)
    have h6700417_R : 6700417 ∈ R :=
      hmemR_of_large 6700417 h6700417_p (by decide) ((by decide : 6700417 ∣ 1 + 2 ^ 32).trans h232_dvd)
    set F32 : Finset ℕ := {641, 6700417}
    have hF32_sub : F32 ⊆ R := by
      intro x hx
      simp only [F32, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hF32_disj : Disjoint F32
        (A8 ∪ A8.image partner ∪ (if 41 ∈ R ∧ n.factorization 41 = 2 then {41} else ∅)) := by
      rw [Finset.disjoint_left]
      intro x hxF hxC
      have hx_val : x = 641 ∨ x = 6700417 := by simpa [F32] using hxF
      rcases Finset.mem_union.mp hxC with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hxP8 := (Finset.mem_filter.mp h1).1
          fin_cases hxP8 <;> omega
        · obtain ⟨y, hyA8, rfl⟩ := Finset.mem_image.mp h2
          have hyP8 := (Finset.mem_filter.mp hyA8).1
          fin_cases hyP8 <;> simp [partner] at hx_val
      · split_ifs at h3 with h41
        · have := Finset.mem_singleton.mp h3; omega
        · exact absurd h3 (Finset.notMem_empty x)
    -- Cardinality bound: A.card <= 5 (because each q in A.erase 41 takes 2 slots, 41 takes 1, F32 takes 2)
    have hA_card_le5 : A.card ≤ 5 := by
      set S41 : Finset ℕ := if 41 ∈ R ∧ n.factorization 41 = 2 then {41} else ∅
      set Core : Finset ℕ := A8 ∪ A8.image partner ∪ S41
      have hCore_sub : Core ⊆ R := by
        intro x hx
        rcases Finset.mem_union.mp hx with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_filter.mp h1).2.1
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
            exact hpartner_mem y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.1
              (Finset.mem_filter.mp hy).2.2
        · dsimp only [S41] at h3
          split_ifs at h3 with h41
          · rw [Finset.mem_singleton.mp h3]; exact h41.1
          · exact absurd h3 (Finset.notMem_empty x)
      have hdisj_S41 : Disjoint (A8 ∪ A8.image partner) S41 := by
        dsimp only [S41]
        split_ifs
        · exact Finset.disjoint_singleton_right.mpr h41_not_pairs
        · exact Finset.disjoint_empty_right _
      have htot_card : (Core ∪ F32).card ≤ 12 := (Finset.card_le_card (Finset.union_subset hCore_sub hF32_sub)).trans hRle12
      rw [Finset.card_union_of_disjoint hF32_disj.symm] at htot_card
      have hF32_card : F32.card = 2 := by decide
      have hCore_card : Core.card = 2 * A8.card + S41.card := by
        dsimp only [Core]
        rw [Finset.card_union_of_disjoint hdisj_S41, Finset.card_union_of_disjoint hA8_partner_disj,
          Finset.card_image_of_injOn hpartner_inj]
        omega
      have hAer_sub : A.erase 41 ⊆ A8 := by
        intro q hq
        obtain ⟨hq41, hqA⟩ := Finset.mem_erase.mp hq
        obtain ⟨hqU, hqR, hqe2⟩ := Finset.mem_filter.mp hqA
        exact Finset.mem_filter.mpr ⟨mem_P8_of_mem_U_ne41 hqU hq41, hqR, hqe2⟩
      have hAer_le : (A.erase 41).card ≤ A8.card := Finset.card_le_card hAer_sub
      by_cases h41 : 41 ∈ R ∧ n.factorization 41 = 2
      · have h41A : 41 ∈ A := Finset.mem_filter.mpr ⟨by decide, h41.1, h41.2⟩
        have hS41_1 : S41.card = 1 := by simp [S41, h41]
        have her : (A.erase 41).card + 1 = A.card := Finset.card_erase_add_one h41A
        omega
      · have h41nA : 41 ∉ A := fun h => h41 (Finset.mem_filter.mp h).2
        have her : (A.erase 41).card = A.card := by rw [Finset.erase_eq_of_notMem h41nA]
        omega
    -- Therefore (U \ A).card >= 2, so prod_{q in A} adjVal q <= (prod_{q in U} adjVal q) / (adjVal 79 * adjVal 89)
    have hAU_sub : A ⊆ U := Finset.filter_subset _ U
    have hUA_ge2 : 2 ≤ (U \ A).card := by
      have h1 : (U \ A).card + A.card = U.card :=
        Finset.card_sdiff_add_card_eq_card hAU_sub
      have hU7 : U.card = 7 := by decide
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (U \ A).card)
    have hxy_sub : ({x, y} : Finset ℕ) ⊆ U \ A := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hUA_prod_ge : adjVal 79 * adjVal 89 ≤ ∏ q ∈ U \ A, adjVal q := by
      have hxy_le : adjVal x * adjVal y ≤ ∏ q ∈ U \ A, adjVal q := by
        rw [← Finset.union_sdiff_of_subset hxy_sub, Finset.prod_union Finset.disjoint_sdiff,
          Finset.prod_pair hxy]
        have hrest_ge1 : (1 : ℚ) ≤ ∏ q ∈ (U \ A) \ {x, y}, adjVal q := by
          rw [← Finset.prod_const_one]
          exact q_prod_le (fun _ _ => by norm_num)
            (fun q hq => adjVal_ge_one q (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1)
        have hnn : 0 ≤ adjVal x * adjVal y :=
          mul_nonneg (adjVal_pos x (Finset.mem_sdiff.mp hx).1).le
            (adjVal_pos y (Finset.mem_sdiff.mp hy).1).le
        nlinarith
      have hmin : adjVal 79 * adjVal 89 ≤ adjVal x * adjVal y :=
        adjVal_pair_ge_min (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
      exact hmin.trans hxy_le
    have hA_le_div : ∏ q ∈ A, adjVal q ≤ (∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89) := by
      have hsplit : (∏ q ∈ A, adjVal q) * ∏ q ∈ U \ A, adjVal q = ∏ q ∈ U, adjVal q := by
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hAU_sub]
      have hpos79 : (0 : ℚ) < adjVal 79 * adjVal 89 :=
        mul_pos (adjVal_pos 79 (by decide)) (adjVal_pos 89 (by decide))
      have hnnA : 0 ≤ ∏ q ∈ A, adjVal q :=
        Finset.prod_nonneg (fun q hq => (adjVal_pos q (Finset.mem_filter.mp hq).1).le)
      rw [le_div_iff₀ hpos79, ← hsplit]
      exact mul_le_mul_of_nonneg_left hUA_prod_ge hnnA
    have hF32_prod : ∏ q ∈ F32, w q ≤
        (((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) * (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0) := by
      rw [Finset.prod_pair (by decide : (641 : ℕ) ≠ 6700417)]
      have h1 := hw_le_sq 641 h641_R
      have h2 := hw_le_sq 6700417 h6700417_R
      exact mul_le_mul h1 h2 (hw_pos _ h6700417_R).le ((hw_pos _ h641_R).le.trans h1)
    have hprod_le := hmain_bound F32 hF32_sub hF32_disj
    have hpow_le : c0 ^ R.card ≤ c0 ^ 12 := pow_le_pow_right₀ hc0_ge1 hRle12
    have hU_val : ∏ q ∈ U, adjVal q = adjVal 29 * adjVal 41 * adjVal 59 * adjVal 61 *
        adjVal 71 * adjVal 79 * adjVal 89 := by
      simp [U, Finset.prod_insert, mul_assoc]
    have hbound :
        ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q < 2 := by
      have h1 : ((1 + (2 : ℚ) ^ a) / (2 : ℚ) ^ a) * (127926272 / 64132211 : ℚ) *
          c0 ^ R.card * ∏ q ∈ R, w q ≤
          ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) *
          c0 ^ 12 * (((∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89)) *
            ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) * (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0))) := by
        rw [ha32]
        have hpos1 : (0 : ℚ) ≤ ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) := by positivity
        have hnn_w : 0 ≤ ∏ q ∈ R, w q := Finset.prod_nonneg (fun q hq => (hw_pos q hq).le)
        have hnn_F : 0 ≤ ∏ q ∈ F32, w q := Finset.prod_nonneg (fun q hq => (hw_pos q (hF32_sub hq)).le)
        have hnn_A : 0 ≤ ∏ q ∈ A, adjVal q :=
          Finset.prod_nonneg (fun q hq => (adjVal_pos q (Finset.mem_filter.mp hq).1).le)
        have hstep_w : ∏ q ∈ R, w q ≤ ((∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89)) *
            ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) * (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0)) :=
          hprod_le.trans (mul_le_mul hA_le_div hF32_prod hnn_F (hnn_A.trans hA_le_div))
        have hstep1 := mul_le_mul hpow_le hstep_w hnn_w (pow_nonneg c0_pos.le _)
        calc ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) *
              c0 ^ R.card * ∏ q ∈ R, w q
            = (((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ R.card * ∏ q ∈ R, w q) := by ring
          _ ≤ (((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ)) *
              (c0 ^ 12 * (((∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89)) *
                ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) *
                  (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0)))) :=
            mul_le_mul_of_nonneg_left hstep1 hpos1
          _ = ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) *
              c0 ^ 12 * (((∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89)) *
                ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) *
                  (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0))) := by ring
      have hnum :
          ((1 + (2 : ℚ) ^ 32) / (2 : ℚ) ^ 32) * (127926272 / 64132211 : ℚ) *
          c0 ^ 12 * (((∏ q ∈ U, adjVal q) / (adjVal 79 * adjVal 89)) *
            ((((641 ^ 2 + 1 : ℚ) / 641 ^ 2) / c0) * (((6700417 ^ 2 + 1 : ℚ) / 6700417 ^ 2) / c0))) < 2 := by
        rw [hU_val]; exact num_bound_32
      linarith
    linarith
