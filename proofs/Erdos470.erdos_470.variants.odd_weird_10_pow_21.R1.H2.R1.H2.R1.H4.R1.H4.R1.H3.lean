import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Odd primitive abundant numbers below 10^21 with 13 prime factors and v_5(n) = 5

Proves step H3 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H4.R1`:
no odd number `n < 10^21` with `¬ 3 ∣ n`, `n.primeFactors.card = 13`, and
`n.factorization 5 = 5` can have all its proper divisors deficient.
The proper divisor `d = 5^4 * ∏ p ∈ S, p` (with `S = n.primeFactors.erase 5`)
yields `781 * ∏ (p + 1) < 1250 * ∏ p` alongside `∏ p < 3.2 * 10^17`, which
contradicts a weighted prime-swap bound on `(p + 1)^M / p^(M - 1)`.
-/

-- Credit: @Saad-Mahmud

namespace OMA.OddWeirdV5Five

open Finset ArithmeticFunction
open scoped BigOperators

private def F11 : Finset ℕ := {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
private def T12 : Finset ℕ := {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
private def Q5 : Finset ℕ := {11, 13, 17, 19, 23}
private def F7 : Finset ℕ := {29, 31, 37, 41, 43, 47, 53}

private lemma sigma_prod_primes (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime) :
    sigma 1 (∏ p ∈ A, p) = ∏ p ∈ A, (p + 1) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert p B hnot ih =>
    have hp' : p.Prime := hp p (mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ B, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp' (hB q hq)).mpr fun heq => hnot (heq ▸ hq)
    have hsigp : sigma 1 p = p + 1 := by
      have h1 := sigma_one_apply_prime_pow hp' (i := 1)
      simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        add_comm] at h1
      exact h1
    rw [prod_insert hnot, prod_insert hnot, isMultiplicative_sigma.map_mul_of_coprime hcop,
      hsigp, ih hB]

private lemma sigma_five4_mul_prod (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ p ≠ 5) :
    sigma 1 (5 ^ 4 * ∏ p ∈ A, p) = 781 * ∏ p ∈ A, (p + 1) := by
  have h5p : Nat.Prime 5 := by decide
  have hcop : (5 ^ 4).Coprime (∏ p ∈ A, p) := by
    refine (Nat.Coprime.prod_right fun p hpm => ?_).pow_left 4
    exact (Nat.coprime_primes h5p (hp p hpm).1).mpr (Ne.symm (hp p hpm).2)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prod_primes A (fun p h => (hp p h).1),
    sigma_one_apply_prime_pow h5p]
  have h781 : (∑ i ∈ range (4 + 1), 5 ^ i) = 781 := by decide
  rw [h781]

private lemma prod_dvd_of_primes {n : ℕ} (A : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime ∧ p ∣ n) : (∏ p ∈ A, p) ∣ n := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | @insert p B hnot ih =>
    have hp' := hA p (mem_insert_self p B)
    have hB : ∀ q ∈ B, q.Prime ∧ q ∣ n := fun q hq => hA q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ B, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp'.1 (hB q hq).1).mpr fun heq => hnot (heq ▸ hq)
    rw [prod_insert hnot]
    exact hcop.mul_dvd_of_dvd_of_dvd hp'.2 (ih hB)

private lemma weighted_swap {F A : Finset ℕ} {K C : ℕ} (hC : 0 < C) (hcard : F.card = A.card)
    (hF : ∀ q ∈ F, (q + 1) ^ (K + 1) ≤ C * q ^ K)
    (hA : ∀ p ∈ A \ F, C * p ^ K ≤ (p + 1) ^ (K + 1)) :
    (∏ q ∈ F, (q + 1) ^ (K + 1)) * (∏ p ∈ A, p ^ K) ≤
      (∏ q ∈ F, q ^ K) * (∏ p ∈ A, (p + 1) ^ (K + 1)) := by
  have hsc : (F \ A).card = (A \ F).card := card_sdiff_eq_card_sdiff_iff.mpr hcard
  have h1 : (∏ q ∈ F \ A, (q + 1) ^ (K + 1)) ≤ C ^ (F \ A).card * ∏ q ∈ F \ A, q ^ K := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq => hF q (mem_sdiff.mp hq).1
  have h2 : C ^ (A \ F).card * (∏ p ∈ A \ F, p ^ K) ≤ ∏ p ∈ A \ F, (p + 1) ^ (K + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => hA p hp
  have hcore : (∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * (∏ p ∈ A \ F, p ^ K) ≤
      (∏ q ∈ F \ A, q ^ K) * (∏ p ∈ A \ F, (p + 1) ^ (K + 1)) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hC (A \ F).card)
    calc
      C ^ (A \ F).card * ((∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * (∏ p ∈ A \ F, p ^ K)) =
          (∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * (C ^ (A \ F).card * (∏ p ∈ A \ F, p ^ K)) := by ring
      _ ≤ (C ^ (F \ A).card * (∏ q ∈ F \ A, q ^ K)) * (∏ p ∈ A \ F, (p + 1) ^ (K + 1)) :=
        Nat.mul_le_mul h1 h2
      _ = C ^ (A \ F).card * ((∏ q ∈ F \ A, q ^ K) * (∏ p ∈ A \ F, (p + 1) ^ (K + 1))) := by
        rw [hsc]; ring
  have hF1 : (∏ q ∈ F, (q + 1) ^ (K + 1)) =
      (∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * ∏ q ∈ F ∩ A, (q + 1) ^ (K + 1) := by
    simpa using (prod_sdiff (inter_subset_left : F ∩ A ⊆ F)).symm
  have hF2 : (∏ q ∈ F, q ^ K) = (∏ q ∈ F \ A, q ^ K) * ∏ q ∈ F ∩ A, q ^ K := by
    simpa using (prod_sdiff (inter_subset_left : F ∩ A ⊆ F)).symm
  have hA1 : (∏ p ∈ A, p ^ K) = (∏ p ∈ A \ F, p ^ K) * ∏ p ∈ F ∩ A, p ^ K := by
    rw [inter_comm]
    simpa using (prod_sdiff (inter_subset_left : A ∩ F ⊆ A)).symm
  have hA2 : (∏ p ∈ A, (p + 1) ^ (K + 1)) =
      (∏ p ∈ A \ F, (p + 1) ^ (K + 1)) * ∏ p ∈ F ∩ A, (p + 1) ^ (K + 1) := by
    rw [inter_comm]
    simpa using (prod_sdiff (inter_subset_left : A ∩ F ⊆ A)).symm
  rw [hF1, hF2, hA1, hA2]
  calc
    (∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * (∏ q ∈ F ∩ A, (q + 1) ^ (K + 1)) *
        ((∏ p ∈ A \ F, p ^ K) * (∏ p ∈ F ∩ A, p ^ K)) =
        ((∏ q ∈ F \ A, (q + 1) ^ (K + 1)) * (∏ p ∈ A \ F, p ^ K)) *
        ((∏ q ∈ F ∩ A, (q + 1) ^ (K + 1)) * (∏ p ∈ F ∩ A, p ^ K)) := by ring
    _ ≤ ((∏ q ∈ F \ A, q ^ K) * (∏ p ∈ A \ F, (p + 1) ^ (K + 1))) *
        ((∏ q ∈ F ∩ A, (q + 1) ^ (K + 1)) * (∏ p ∈ F ∩ A, p ^ K)) :=
      Nat.mul_le_mul_right _ hcore
    _ = (∏ q ∈ F \ A, q ^ K) * (∏ q ∈ F ∩ A, q ^ K) *
        ((∏ p ∈ A \ F, (p + 1) ^ (K + 1)) * (∏ p ∈ F ∩ A, (p + 1) ^ (K + 1))) := by ring

private lemma combine_ineq {a b c d f1 f2 p1 p2 s : ℕ}
    (h1 : f1 * p1 ≤ f2 * p2) (h2 : a * p2 < b * (s * p1)) (h3 : c * s < d)
    (hf2 : 0 < f2) (hb : 0 < b) (hc : 0 < c) (hp1 : 0 < p1) :
    c * a * f1 < d * b * f2 := by
  have hcontr : c * a * f1 * p1 < d * b * f2 * p1 := by
    calc
      c * a * f1 * p1 = c * a * (f1 * p1) := by ring
      _ ≤ c * a * (f2 * p2) := Nat.mul_le_mul_left _ h1
      _ = c * f2 * (a * p2) := by ring
      _ < c * f2 * (b * (s * p1)) := Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos hc hf2)
      _ = (c * s) * (b * f2 * p1) := by ring
      _ < d * (b * f2 * p1) := Nat.mul_lt_mul_of_pos_right h3 (Nat.mul_pos (Nat.mul_pos hb hf2) hp1)
      _ = d * b * f2 * p1 := by ring
  exact Nat.lt_of_mul_lt_mul_right hcontr

private lemma ratio_ge_of_ge {K C p : ℕ} (hC : C ≤ p + 1) :
    C * p ^ K ≤ (p + 1) ^ (K + 1) := by
  have hpow : p ^ K ≤ (p + 1) ^ K := Nat.pow_le_pow_left (Nat.le_succ p) K
  rw [pow_succ']
  exact Nat.mul_le_mul hC hpow

private lemma swap_one_T12 {S : Finset ℕ} (hSc : S.card = 12)
    (hSbig : ∀ p ∈ S \ T12, 59 ≤ p) {q : ℕ} (hq : q ∈ T12 \ S) :
    59 * (∏ p ∈ T12, p) ≤ q * ∏ p ∈ S, p := by
  have hTc : T12.card = 12 := by decide
  have hTle : ∀ p ∈ T12, p ≤ 53 := by decide
  have hcard : (T12 \ S).card = (S \ T12).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hTc.trans hSc.symm)
  have hpos : 0 < (S \ T12).card := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨q, hq⟩
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hce : ((T12 \ S).erase q).card = ((S \ T12).erase r).card := by
    rw [card_erase_of_mem hq, card_erase_of_mem hr, hcard]
  have h1 : (∏ p ∈ (T12 \ S).erase q, p) ≤ 53 ^ ((T12 \ S).erase q).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm =>
      hTle p (mem_sdiff.mp (mem_erase.mp hm).2).1
  have h2 : 53 ^ ((S \ T12).erase r).card ≤ ∏ p ∈ (S \ T12).erase r, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => by
      have := hSbig p (mem_erase.mp hm).2; omega
  have hr59 : 59 ≤ r := hSbig r hr
  have hmain : 59 * (∏ p ∈ T12 \ S, p) ≤ q * ∏ p ∈ S \ T12, p := by
    rw [← mul_prod_erase _ _ hq, ← mul_prod_erase _ _ hr]
    calc
      59 * (q * ∏ p ∈ (T12 \ S).erase q, p) = q * (59 * ∏ p ∈ (T12 \ S).erase q, p) := by ring
      _ ≤ q * (r * ∏ p ∈ (S \ T12).erase r, p) := by
        apply Nat.mul_le_mul_left
        rw [hce] at h1
        exact Nat.mul_le_mul hr59 (h1.trans h2)
  have hTsplit : (∏ p ∈ T12, p) = (∏ p ∈ T12 \ S, p) * ∏ p ∈ T12 ∩ S, p := by
    simpa using (prod_sdiff (f := id) (inter_subset_left : T12 ∩ S ⊆ T12)).symm
  have hSsplit : (∏ p ∈ S, p) = (∏ p ∈ S \ T12, p) * ∏ p ∈ T12 ∩ S, p := by
    rw [inter_comm]
    simpa using (prod_sdiff (f := id) (inter_subset_left : S ∩ T12 ⊆ S)).symm
  rw [hTsplit, hSsplit, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hmain

private lemma case2_F11_le : ∀ q ∈ F11, (q + 1) ^ 21 ≤ 75 * q ^ 20 := by decide +kernel

private lemma case2_outside_ge (p : ℕ) (hp : 53 ≤ p) : 75 * p ^ 20 ≤ (p + 1) ^ 21 := by
  by_cases h75 : 75 ≤ p + 1
  · exact ratio_ge_of_ge (K := 20) h75
  · have hsmall : ∀ x : Fin 74, 53 ≤ x.val → 75 * x.val ^ 20 ≤ (x.val + 1) ^ 21 := by decide +kernel
    exact hsmall ⟨p, by omega⟩ hp

private lemma case2_final_num :
    320000000000000000 * 8750 ^ 21 * (∏ q ∈ F11, q ^ 20) ≤
      7 * 6248 ^ 21 * (∏ q ∈ F11, (q + 1) ^ 21) := by decide +kernel

private lemma case1_F7_le : ∀ q ∈ F7, (q + 1) ^ 35 ≤ 102 * q ^ 34 := by decide +kernel

private lemma case1_outside_ge (p : ℕ) (hp : 59 ≤ p) : 102 * p ^ 34 ≤ (p + 1) ^ 35 := by
  by_cases h102 : 102 ≤ p + 1
  · exact ratio_ge_of_ge (K := 34) h102
  · have hsmall : ∀ x : Fin 101, 59 ≤ x.val → 102 * x.val ^ 34 ≤ (x.val + 1) ^ 35 := by decide +kernel
    exact hsmall ⟨p, by omega⟩ hp

private lemma case1_final_num :
    320000000000000000 * 1327933750 ^ 35 * (∏ q ∈ F7, q ^ 34) ≤
      1062347 * 1133637120 ^ 35 * (∏ q ∈ F7, (q + 1) ^ 35) := by decide +kernel

private theorem no_solution {n : ℕ} (hn : n < 10 ^ 21) (hodd : Odd n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hno3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 13) (he5 : n.factorization 5 = 5) : False := by
  have hnpos : 0 < n := hodd.pos
  have h5p : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  set S := n.primeFactors.erase 5 with hSdef
  have hSc : S.card = 12 := by simp [hSdef, card_erase_of_mem h5mem, hcard]
  have hSp : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ 5 < p := by
    intro p hp
    obtain ⟨hne5, hpm⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hdv := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpr, hdv, ?_⟩
    have h2 := hpr.two_le
    have hno2 := hodd.not_two_dvd_nat
    by_contra! hle
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hno2 hdv
    · exact hno3 hdv
    · exact (by decide : ¬ Nat.Prime 4) hpr
    · exact hne5 rfl
  have hrest : (∏ p ∈ S, p) ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    have hpm := (mem_erase.mp hp).2
    have hpos : 0 < n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpm
      omega
    simpa using (Nat.pow_le_pow_right (hSp p hp).1.pos hpos : p ^ 1 ≤ p ^ n.factorization p)
  have hprod_eq : (∏ p ∈ S, p ^ n.factorization p) * 5 ^ 5 = n := by
    have h5pow : (5 : ℕ) ^ 5 = 5 ^ n.factorization 5 := by rw [he5]
    rw [h5pow, show (∏ p ∈ S, p ^ n.factorization p) * 5 ^ n.factorization 5 =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p from prod_erase_mul _ _ h5mem]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hnpos.ne'
  have hSprod : (∏ p ∈ S, p) < 320000000000000000 := by
    have hmul : (∏ p ∈ S, p) * 5 ^ 5 ≤ n := by
      rw [← hprod_eq]
      exact Nat.mul_le_mul_right _ hrest
    omega
  -- Proper divisor d = 5^4 * ∏ p ∈ S, p is deficient
  have h55dvd : 5 ^ 5 ∣ n := by
    have hord := Nat.ordProj_dvd n 5
    rw [he5] at hord
    exact hord
  have hSdvd : (∏ p ∈ S, p) ∣ n :=
    prod_dvd_of_primes S fun p hp => ⟨(hSp p hp).1, (hSp p hp).2.1⟩
  have h55cop : (5 ^ 5).Coprime (∏ p ∈ S, p) := by
    refine (Nat.Coprime.prod_right fun p hp => ?_).pow_left 5
    exact (Nat.coprime_primes h5p (hSp p hp).1).mpr (by have := (hSp p hp).2.2; omega)
  have h5d_dvd : 5 ^ 5 * (∏ p ∈ S, p) ∣ n := h55cop.mul_dvd_of_dvd_of_dvd h55dvd hSdvd
  set d := 5 ^ 4 * ∏ p ∈ S, p
  have hd_dvd : d ∣ n := dvd_trans ⟨5, by dsimp [d]; ring⟩ h5d_dvd
  have hd_pos : 0 < d := Nat.mul_pos (by decide) (prod_pos fun p hp => (hSp p hp).1.pos)
  have hd_lt : d < n := by
    have hle : 5 * d ≤ n := by
      have : 5 * d = 5 ^ 5 * ∏ p ∈ S, p := by dsimp [d]; ring
      rw [this]
      exact Nat.le_of_dvd hnpos h5d_dvd
    omega
  have hdef : d.Deficient := hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩)
  have hsig : sigma 1 d = ∑ x ∈ d.divisors, x := by simp [sigma_apply]
  have hsig_val : sigma 1 d = 781 * ∏ p ∈ S, (p + 1) :=
    sigma_five4_mul_prod S fun p hp => ⟨(hSp p hp).1, by have := (hSp p hp).2.2; omega⟩
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  unfold Nat.Deficient at hdef
  have hd_eq : d = 625 * ∏ p ∈ S, p := rfl
  have hratio : 781 * (∏ p ∈ S, (p + 1)) < 1250 * ∏ p ∈ S, p := by omega
  by_cases h7 : 7 ∈ S
  · -- Case 2: 7 ∈ S; let A = S.erase 7 (11 primes >= 11)
    set A := S.erase 7
    have hAc : A.card = 11 := by simp [A, card_erase_of_mem h7, hSc]
    have hF11c : F11.card = 11 := by decide
    have hA11 : ∀ p ∈ A, p.Prime ∧ 11 ≤ p := by
      intro p hp
      obtain ⟨hne7, hpS⟩ := mem_erase.mp hp
      obtain ⟨hpr, _, hgt5⟩ := hSp p hpS
      refine ⟨hpr, ?_⟩
      by_contra! hlt
      have census : ∀ x : Fin 11, x.val.Prime → 5 < x.val → x.val = 7 := by decide
      exact hne7 (census ⟨p, hlt⟩ hpr hgt5)
    have hAout : ∀ p ∈ A \ F11, 75 * p ^ 20 ≤ (p + 1) ^ 21 := by
      intro p hp
      obtain ⟨hpA, hpF⟩ := mem_sdiff.mp hp
      obtain ⟨hpr, h11⟩ := hA11 p hpA
      have h53 : 53 ≤ p := by
        by_contra! hlt
        have census : ∀ x : Fin 53, x.val.Prime → 11 ≤ x.val → x.val ∈ F11 := by decide
        exact hpF (census ⟨p, hlt⟩ hpr h11)
      exact case2_outside_ge p h53
    have hswap := weighted_swap (K := 20) (C := 75) (by decide) (hF11c.trans hAc.symm)
      case2_F11_le hAout
    have hAprod : 7 * (∏ p ∈ A, p) < 320000000000000000 := by
      have h2 : (∏ p ∈ S, p) = 7 * ∏ p ∈ A, p := (mul_prod_erase S id h7).symm
      rw [← h2]
      exact hSprod
    have hAratio : 6248 * (∏ p ∈ A, (p + 1)) < 8750 * ∏ p ∈ A, p := by
      have h1 : (∏ p ∈ S, (p + 1)) = 8 * ∏ p ∈ A, (p + 1) := by
        simpa using (mul_prod_erase S (fun p => p + 1) h7).symm
      have h2 : (∏ p ∈ S, p) = 7 * ∏ p ∈ A, p := (mul_prod_erase S id h7).symm
      rw [h1, h2] at hratio
      omega
    have hpow21 : (6248 * (∏ p ∈ A, (p + 1))) ^ 21 < (8750 * (∏ p ∈ A, p)) ^ 21 :=
      Nat.pow_lt_pow_left hAratio (by decide)
    rw [mul_pow, mul_pow, ← prod_pow, ← prod_pow] at hpow21
    have hApow_split : (∏ p ∈ A, p ^ 21) = (∏ p ∈ A, p) * ∏ p ∈ A, p ^ 20 := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [pow_succ']
    rw [hApow_split] at hpow21
    have hApos20 : 0 < ∏ p ∈ A, p ^ 20 :=
      prod_pos fun p hp => pow_pos (hA11 p hp).1.pos 20
    have hFpos20 : 0 < ∏ q ∈ F11, q ^ 20 :=
      prod_pos fun q hq => pow_pos (by
        have : ∀ x ∈ F11, 0 < x := by decide
        exact this q hq) 20
    have hlt := combine_ineq hswap hpow21 hAprod hFpos20 (by positivity) (by decide) hApos20
    exact Nat.not_lt.mpr case2_final_num hlt
  · -- Case 1: 7 ∉ S; all 12 primes in S are >= 11
    have hS11 : ∀ p ∈ S, p.Prime ∧ 11 ≤ p := by
      intro p hp
      obtain ⟨hpr, _, hgt5⟩ := hSp p hp
      refine ⟨hpr, ?_⟩
      by_contra! hlt
      have census : ∀ x : Fin 11, x.val.Prime → 5 < x.val → x.val = 7 := by decide
      exact h7 (census ⟨p, hlt⟩ hpr hgt5 ▸ hp)
    have hSbig12 : ∀ p ∈ S \ T12, 59 ≤ p := by
      intro p hp
      obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
      obtain ⟨hpr, h11⟩ := hS11 p hpS
      by_contra! hlt
      have census : ∀ x : Fin 59, x.val.Prime → 11 ≤ x.val → x.val ∈ T12 := by decide
      exact hpT (census ⟨p, hlt⟩ hpr h11)
    have hT12p : (∏ p ∈ T12, p) = 155186468939000213 := by decide
    have hQ5S : Q5 ⊆ S := by
      intro q hq
      have hqT : q ∈ T12 := by
        have : Q5 ⊆ T12 := by decide
        exact this hq
      have hq23 : q ≤ 23 := by
        have : ∀ x ∈ Q5, x ≤ 23 := by decide
        exact this q hq
      by_contra hqS
      have h1 := swap_one_T12 hSc hSbig12 (mem_sdiff.mpr ⟨hqT, hqS⟩)
      rw [hT12p] at h1
      have hmul : q * ∏ p ∈ S, p ≤ 23 * ∏ p ∈ S, p := Nat.mul_le_mul_right _ hq23
      omega
    set A := S \ Q5
    have hQ5c : Q5.card = 5 := by decide
    have hAc : A.card = 7 := by
      have hc := card_sdiff (t := S) (s := Q5)
      rw [inter_eq_left.mpr hQ5S] at hc
      change A.card = S.card - Q5.card at hc
      omega
    have hF7c : F7.card = 7 := by decide
    have hA29 : ∀ p ∈ A, p.Prime ∧ 29 ≤ p := by
      intro p hp
      obtain ⟨hpS, hpQ⟩ := mem_sdiff.mp hp
      obtain ⟨hpr, h11⟩ := hS11 p hpS
      refine ⟨hpr, ?_⟩
      by_contra! hlt
      have census : ∀ x : Fin 29, x.val.Prime → 11 ≤ x.val → x.val ∈ Q5 := by decide
      exact hpQ (census ⟨p, hlt⟩ hpr h11)
    have hAout : ∀ p ∈ A \ F7, 102 * p ^ 34 ≤ (p + 1) ^ 35 := by
      intro p hp
      obtain ⟨hpA, hpF⟩ := mem_sdiff.mp hp
      obtain ⟨hpr, h29⟩ := hA29 p hpA
      have h59 : 59 ≤ p := by
        by_contra! hlt
        have census : ∀ x : Fin 59, x.val.Prime → 29 ≤ x.val → x.val ∈ F7 := by decide
        exact hpF (census ⟨p, hlt⟩ hpr h29)
      exact case1_outside_ge p h59
    have hswap := weighted_swap (K := 34) (C := 102) (by decide) (hF7c.trans hAc.symm)
      case1_F7_le hAout
    have hQ5p : (∏ q ∈ Q5, q) = 1062347 := by decide
    have hQ5s : (∏ q ∈ Q5, (q + 1)) = 1451520 := by decide
    have hAprod : 1062347 * (∏ p ∈ A, p) < 320000000000000000 := by
      have hsp : (∏ p ∈ S, p) = (∏ p ∈ A, p) * ∏ q ∈ Q5, q := (prod_sdiff hQ5S).symm
      rw [hsp, hQ5p] at hSprod
      omega
    have hAratio : 1133637120 * (∏ p ∈ A, (p + 1)) < 1327933750 * ∏ p ∈ A, p := by
      have h1 : (∏ p ∈ S, (p + 1)) = (∏ p ∈ A, (p + 1)) * ∏ q ∈ Q5, (q + 1) :=
        (prod_sdiff hQ5S).symm
      have h2 : (∏ p ∈ S, p) = (∏ p ∈ A, p) * ∏ q ∈ Q5, q := (prod_sdiff hQ5S).symm
      rw [h1, h2, hQ5s, hQ5p] at hratio
      omega
    have hpow35 : (1133637120 * (∏ p ∈ A, (p + 1))) ^ 35 <
        (1327933750 * (∏ p ∈ A, p)) ^ 35 :=
      Nat.pow_lt_pow_left hAratio (by decide)
    rw [mul_pow, mul_pow, ← prod_pow, ← prod_pow] at hpow35
    have hApow_split : (∏ p ∈ A, p ^ 35) = (∏ p ∈ A, p) * ∏ p ∈ A, p ^ 34 := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p _ => ?_
      rw [pow_succ']
    rw [hApow_split] at hpow35
    have hApos34 : 0 < ∏ p ∈ A, p ^ 34 :=
      prod_pos fun p hp => pow_pos (hA29 p hp).1.pos 34
    have hFpos34 : 0 < ∏ q ∈ F7, q ^ 34 :=
      prod_pos fun q hq => pow_pos (by
        have : ∀ x ∈ F7, 0 < x := by decide
        exact this q hq) 34
    have hlt := combine_ineq hswap hpow35 hAprod hFpos34 (by positivity) (by decide) hApos34
    exact Nat.not_lt.mpr case1_final_num hlt

end OMA.OddWeirdV5Five

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro n hn hodd _ hprim hno3 hcard he5
  exact False.elim (OMA.OddWeirdV5Five.no_solution hn hodd hprim hno3 hcard he5)
