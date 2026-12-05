import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Odd primitive abundant numbers below 10^21 with 13 prime factors and v_5(n) = 6

Proves step H4 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H4.R1`:
no odd number `n < 10^21` with `¬ 3 ∣ n`, `n.primeFactors.card = 13`, and
`n.factorization 5 = 6` can have all its proper divisors deficient.
-/

-- Credit: @Saad-Mahmud

namespace OMA.OddWeirdV5Six

open Finset ArithmeticFunction
open scoped BigOperators

private def T : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
private def P5 : Finset ℕ := {7, 11, 13, 17, 19}
private def U : Finset ℕ := {23, 29, 31, 37, 41, 43, 47}
private def T2 : Finset ℕ := {53, 59}
private def T5 : Finset ℕ := {53, 59, 61, 67, 71}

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

private lemma sigma_five6_mul_prod (A : Finset ℕ) (hp : ∀ p ∈ A, p.Prime ∧ p ≠ 5) :
    sigma 1 (5 ^ 6 * ∏ p ∈ A, p) = 19531 * ∏ p ∈ A, (p + 1) := by
  have h5p : Nat.Prime 5 := by decide
  have hcop : (5 ^ 6).Coprime (∏ p ∈ A, p) := by
    refine (Nat.Coprime.prod_right fun p hpm => ?_).pow_left 6
    exact (Nat.coprime_primes h5p (hp p hpm).1).mpr (Ne.symm (hp p hpm).2)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prod_primes A (fun p h => (hp p h).1),
    sigma_one_apply_prime_pow h5p]
  have h19531 : (∑ i ∈ range (6 + 1), 5 ^ i) = 19531 := by decide
  rw [h19531]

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

private lemma not_deficient_of_subset {n : ℕ} (hnpos : 0 < n) (he5 : n.factorization 5 = 6)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    {S A : Finset ℕ} (hS : S = n.primeFactors.erase 5)
    (hAS : A ⊆ S) (hcard : A.card < S.card)
    (hineq : 2 * (15625 * ∏ p ∈ A, p) ≤ 19531 * ∏ p ∈ A, (p + 1)) : False := by
  have h5p : Nat.Prime 5 := by decide
  have hSp : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ p ≠ 5 := by
    intro p hp
    rw [hS, mem_erase] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp.2, Nat.dvd_of_mem_primeFactors hp.2, hp.1⟩
  have hAp : ∀ p ∈ A, p.Prime ∧ p ≠ 5 := fun p hp => ⟨(hSp p (hAS hp)).1, (hSp p (hAS hp)).2.2⟩
  have h5dvd : 5 ^ 6 ∣ n := by
    rw [← he5]
    exact Nat.ordProj_dvd n 5
  have hAdvd : (∏ p ∈ A, p) ∣ n := prod_dvd_of_primes A fun p hp => ⟨(hSp p (hAS hp)).1, (hSp p (hAS hp)).2.1⟩
  have h5cop : (5 ^ 6).Coprime (∏ p ∈ A, p) := by
    refine (Nat.Coprime.prod_right fun p hp => ?_).pow_left 6
    exact (Nat.coprime_primes h5p (hSp p (hAS hp)).1).mpr (Ne.symm (hSp p (hAS hp)).2.2)
  set d := 5 ^ 6 * ∏ p ∈ A, p
  have hddvd : d ∣ n := h5cop.mul_dvd_of_dvd_of_dvd h5dvd hAdvd
  have hSA : (S \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ A := sdiff_eq_empty_iff_subset.mp hemp
    have := card_le_card hsub
    omega
  obtain ⟨r, hr⟩ := hSA
  obtain ⟨hrS, hrA⟩ := mem_sdiff.mp hr
  have hrp := hSp r hrS
  have hrcop : r.Coprime d := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact ((Nat.coprime_primes hrp.1 h5p).mpr hrp.2.2).pow_right 6
    · refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hrp.1 (hSp p (hAS hp)).1).mpr fun heq => hrA (heq ▸ hp)
  have hrdvd : r * d ∣ n := hrcop.mul_dvd_of_dvd_of_dvd hrp.2.1 hddvd
  have hdpos : 0 < d := by
    refine Nat.mul_pos (by decide) (Finset.prod_pos fun p hp => (hSp p (hAS hp)).1.pos)
  have hrle : r * d ≤ n := Nat.le_of_dvd hnpos hrdvd
  have hr2 : 2 ≤ r := hrp.1.two_le
  have hdlt : d < n := by nlinarith
  have hdef : d.Deficient := hprim d (Nat.mem_properDivisors.mpr ⟨hddvd, hdlt⟩)
  have hsig : sigma 1 d = ∑ x ∈ d.divisors, x := by
    simp [sigma_apply]
  have hsig_val : sigma 1 d = 19531 * ∏ p ∈ A, (p + 1) := sigma_five6_mul_prod A hAp
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsig
  unfold Nat.Deficient at hdef
  have hd_eq : d = 15625 * ∏ p ∈ A, p := rfl
  omega

private lemma prod_ge_T2 (B : Finset ℕ) (hc : B.card = 2)
    (hp : ∀ p ∈ B, p.Prime ∧ 53 ≤ p) : 3127 ≤ ∏ p ∈ B, p := by
  have hT2c : T2.card = 2 := by decide
  have hT2p : (∏ p ∈ T2, p) = 3127 := by decide
  have hT2le : ∀ p ∈ T2, p ≤ 59 := by decide
  have hBge : ∀ p ∈ B \ T2, 59 ≤ p := by
    intro p hm
    obtain ⟨hb, ht⟩ := mem_sdiff.mp hm
    obtain ⟨prime, ge⟩ := hp p hb
    by_contra! lt
    have census : ∀ q : Fin 59, q.val.Prime → 53 ≤ q.val → q.val ∈ T2 := by decide
    exact ht (census ⟨p, lt⟩ prime ge)
  have hcard : (T2 \ B).card = (B \ T2).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hT2c.trans hc.symm)
  have hsmall : (∏ p ∈ T2 \ B, p) ≤ 59 ^ (T2 \ B).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => hT2le p (mem_sdiff.mp hm).1
  have hlarge : 59 ^ (B \ T2).card ≤ ∏ p ∈ B \ T2, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hBge
  rw [← hT2p]
  calc
    (∏ p ∈ T2, p) = (∏ p ∈ T2 \ B, p) * ∏ p ∈ T2 ∩ B, p := by
      simpa using (prod_sdiff (f := id) (inter_subset_left : T2 ∩ B ⊆ T2)).symm
    _ ≤ (∏ p ∈ B \ T2, p) * ∏ p ∈ T2 ∩ B, p := by
      rw [hcard] at hsmall
      exact Nat.mul_le_mul_right _ (hsmall.trans hlarge)
    _ = ∏ p ∈ B, p := by
      rw [inter_comm]
      simpa using prod_sdiff (f := id) (inter_subset_left : B ∩ T2 ⊆ B)

private lemma prod_ge_T5 (B : Finset ℕ) (hc : B.card = 5)
    (hp : ∀ p ∈ B, p.Prime ∧ 53 ≤ p) : 907383479 ≤ ∏ p ∈ B, p := by
  have hT5c : T5.card = 5 := by decide
  have hT5p : (∏ p ∈ T5, p) = 907383479 := by decide
  have hT5le : ∀ p ∈ T5, p ≤ 71 := by decide
  have hBge : ∀ p ∈ B \ T5, 71 ≤ p := by
    intro p hm
    obtain ⟨hb, ht⟩ := mem_sdiff.mp hm
    obtain ⟨prime, ge⟩ := hp p hb
    by_contra! lt
    have census : ∀ q : Fin 71, q.val.Prime → 53 ≤ q.val → q.val ∈ T5 := by decide
    exact ht (census ⟨p, lt⟩ prime ge)
  have hcard : (T5 \ B).card = (B \ T5).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hT5c.trans hc.symm)
  have hsmall : (∏ p ∈ T5 \ B, p) ≤ 71 ^ (T5 \ B).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => hT5le p (mem_sdiff.mp hm).1
  have hlarge : 71 ^ (B \ T5).card ≤ ∏ p ∈ B \ T5, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) hBge
  rw [← hT5p]
  calc
    (∏ p ∈ T5, p) = (∏ p ∈ T5 \ B, p) * ∏ p ∈ T5 ∩ B, p := by
      simpa using (prod_sdiff (f := id) (inter_subset_left : T5 ∩ B ⊆ T5)).symm
    _ ≤ (∏ p ∈ B \ T5, p) * ∏ p ∈ T5 ∩ B, p := by
      rw [hcard] at hsmall
      exact Nat.mul_le_mul_right _ (hsmall.trans hlarge)
    _ = ∏ p ∈ B, p := by
      rw [inter_comm]
      simpa using prod_sdiff (f := id) (inter_subset_left : B ∩ T5 ⊆ B)

private lemma swap_one {S : Finset ℕ} (hSc : S.card = 12)
    (hSbig : ∀ p ∈ S \ T, 53 ≤ p) {q : ℕ} (hq : q ∈ T \ S) :
    53 * (∏ p ∈ T, p) ≤ q * ∏ p ∈ S, p := by
  have hTc : T.card = 12 := by decide
  have hTle : ∀ p ∈ T, p ≤ 47 := by decide
  have hcard : (T \ S).card = (S \ T).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hTc.trans hSc.symm)
  have hpos : 0 < (S \ T).card := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨q, hq⟩
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  have hce : ((T \ S).erase q).card = ((S \ T).erase r).card := by
    rw [card_erase_of_mem hq, card_erase_of_mem hr, hcard]
  have h1 : (∏ p ∈ (T \ S).erase q, p) ≤ 47 ^ ((T \ S).erase q).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm =>
      hTle p (mem_sdiff.mp (mem_erase.mp hm).2).1
  have h2 : 47 ^ ((S \ T).erase r).card ≤ ∏ p ∈ (S \ T).erase r, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => by
      have := hSbig p (mem_erase.mp hm).2; omega
  have hr53 : 53 ≤ r := hSbig r hr
  have hmain : 53 * (∏ p ∈ T \ S, p) ≤ q * ∏ p ∈ S \ T, p := by
    rw [← mul_prod_erase _ _ hq, ← mul_prod_erase _ _ hr]
    calc
      53 * (q * ∏ p ∈ (T \ S).erase q, p) = q * (53 * ∏ p ∈ (T \ S).erase q, p) := by ring
      _ ≤ q * (r * ∏ p ∈ (S \ T).erase r, p) := by
        apply Nat.mul_le_mul_left
        rw [hce] at h1
        exact Nat.mul_le_mul hr53 (h1.trans h2)
  have hTsplit : (∏ p ∈ T, p) = (∏ p ∈ T \ S, p) * ∏ p ∈ T ∩ S, p := by
    simpa using (prod_sdiff (f := id) (inter_subset_left : T ∩ S ⊆ T)).symm
  have hSsplit : (∏ p ∈ S, p) = (∏ p ∈ S \ T, p) * ∏ p ∈ T ∩ S, p := by
    rw [inter_comm]
    simpa using (prod_sdiff (f := id) (inter_subset_left : S ∩ T ⊆ S)).symm
  rw [hTsplit, hSsplit, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hmain

private lemma swap_two {S : Finset ℕ} (hSc : S.card = 12)
    (hSbig : ∀ p ∈ S \ T, p.Prime ∧ 53 ≤ p)
    {q1 q2 : ℕ} (hq1 : q1 ∈ T \ S) (hq2 : q2 ∈ T \ S) (hne : q1 ≠ q2) :
    3127 * (∏ p ∈ T, p) ≤ q1 * q2 * ∏ p ∈ S, p := by
  have hTc : T.card = 12 := by decide
  have hTle : ∀ p ∈ T, p ≤ 47 := by decide
  have hcard : (T \ S).card = (S \ T).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hTc.trans hSc.symm)
  let A2 : Finset ℕ := {q1, q2}
  have hA2sub : A2 ⊆ T \ S := by
    intro x hx
    simp only [A2, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hA2c : A2.card = 2 := card_pair hne
  have h2le : 2 ≤ (S \ T).card := by
    rw [← hcard, ← hA2c]
    exact card_le_card hA2sub
  obtain ⟨B2, hB2sub, hB2c⟩ := exists_subset_card_eq h2le
  have hB2prod : 3127 ≤ ∏ p ∈ B2, p :=
    prod_ge_T2 B2 hB2c fun p hp => hSbig p (hB2sub hp)
  have hremc : ((T \ S) \ A2).card = ((S \ T) \ B2).card := by
    have h1c := card_sdiff (t := T \ S) (s := A2)
    have h2c := card_sdiff (t := S \ T) (s := B2)
    rw [inter_eq_left.mpr hA2sub] at h1c
    rw [inter_eq_left.mpr hB2sub] at h2c
    omega
  have h1 : (∏ p ∈ (T \ S) \ A2, p) ≤ 47 ^ ((T \ S) \ A2).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm =>
      hTle p (mem_sdiff.mp (mem_sdiff.mp hm).1).1
  have h2 : 47 ^ ((S \ T) \ B2).card ≤ ∏ p ∈ (S \ T) \ B2, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => by
      have := (hSbig p (mem_sdiff.mp hm).1).2; omega
  have hA2p : (∏ p ∈ A2, p) = q1 * q2 := prod_pair hne
  have hmain : 3127 * (∏ p ∈ T \ S, p) ≤ q1 * q2 * ∏ p ∈ S \ T, p := by
    rw [← prod_sdiff hA2sub, ← prod_sdiff hB2sub, hA2p]
    calc
      3127 * ((∏ p ∈ (T \ S) \ A2, p) * (q1 * q2)) =
          q1 * q2 * (3127 * ∏ p ∈ (T \ S) \ A2, p) := by ring
      _ ≤ q1 * q2 * ((∏ p ∈ B2, p) * ∏ p ∈ (S \ T) \ B2, p) := by
        apply Nat.mul_le_mul_left
        rw [hremc] at h1
        exact Nat.mul_le_mul hB2prod (h1.trans h2)
      _ = q1 * q2 * ((∏ p ∈ (S \ T) \ B2, p) * ∏ p ∈ B2, p) := by ring
  have hTsplit : (∏ p ∈ T, p) = (∏ p ∈ T \ S, p) * ∏ p ∈ T ∩ S, p := by
    simpa using (prod_sdiff (f := id) (inter_subset_left : T ∩ S ⊆ T)).symm
  have hSsplit : (∏ p ∈ S, p) = (∏ p ∈ S \ T, p) * ∏ p ∈ T ∩ S, p := by
    rw [inter_comm]
    simpa using (prod_sdiff (f := id) (inter_subset_left : S ∩ T ⊆ S)).symm
  rw [hTsplit, hSsplit, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hmain

private lemma sdiff_card_le_four {S : Finset ℕ} (hSc : S.card = 12)
    (hSbig : ∀ p ∈ S \ T, p.Prime ∧ 53 ≤ p)
    (hprod : (∏ p ∈ S, p) < 64000000000000000) : (T \ S).card ≤ 4 := by
  by_contra! h5
  have hTc : T.card = 12 := by decide
  have hTp : (∏ p ∈ T, p) = 20496326086283047 := by decide
  have hTle : ∀ p ∈ T, p ≤ 47 := by decide
  have hcard : (T \ S).card = (S \ T).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hTc.trans hSc.symm)
  obtain ⟨B5, hB5sub, hB5c⟩ := exists_subset_card_eq (hcard ▸ h5 : 5 ≤ (S \ T).card)
  have hB5p : 907383479 ≤ ∏ p ∈ B5, p :=
    prod_ge_T5 B5 hB5c fun p hp => hSbig p (hB5sub hp)
  have hTSle : (∏ p ∈ T \ S, p) ≤ 47 ^ (T \ S).card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => hTle p (mem_sdiff.mp hm).1
  have hremge : 47 ^ ((S \ T) \ B5).card ≤ ∏ p ∈ (S \ T) \ B5, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) fun p hm => by
      have := (hSbig p (mem_sdiff.mp hm).1).2; omega
  have hpow : 47 ^ (T \ S).card = 47 ^ 5 * 47 ^ ((S \ T) \ B5).card := by
    have h5c := card_sdiff (t := S \ T) (s := B5)
    rw [inter_eq_left.mpr hB5sub] at h5c
    rw [← pow_add]
    congr 1
    omega
  have hmain : 907383479 * (∏ p ∈ T \ S, p) ≤ 47 ^ 5 * ∏ p ∈ S \ T, p := by
    rw [← prod_sdiff hB5sub]
    calc
      907383479 * (∏ p ∈ T \ S, p) ≤ 907383479 * 47 ^ (T \ S).card :=
        Nat.mul_le_mul_left _ hTSle
      _ = 47 ^ 5 * (907383479 * 47 ^ ((S \ T) \ B5).card) := by rw [hpow]; ring
      _ ≤ 47 ^ 5 * ((∏ p ∈ B5, p) * ∏ p ∈ (S \ T) \ B5, p) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hB5p hremge)
      _ = 47 ^ 5 * ((∏ p ∈ (S \ T) \ B5, p) * ∏ p ∈ B5, p) := by ring
  have hTsplit : (∏ p ∈ T, p) = (∏ p ∈ T \ S, p) * ∏ p ∈ T ∩ S, p := by
    simpa using (prod_sdiff (f := id) (inter_subset_left : T ∩ S ⊆ T)).symm
  have hSsplit : (∏ p ∈ S, p) = (∏ p ∈ S \ T, p) * ∏ p ∈ T ∩ S, p := by
    rw [inter_comm]
    simpa using (prod_sdiff (f := id) (inter_subset_left : S ∩ T ⊆ S)).symm
  have hbound : 907383479 * (∏ p ∈ T, p) ≤ 47 ^ 5 * ∏ p ∈ S, p := by
    rw [hTsplit, hSsplit, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hmain
  rw [hTp] at hbound
  omega

private lemma case_erase_17 :
    2 * (15625 * ∏ p ∈ T.erase 17, p) ≤ 19531 * ∏ p ∈ T.erase 17, (p + 1) := by decide

private lemma case_erase_19 :
    2 * (15625 * ∏ p ∈ T.erase 19, p) ≤ 19531 * ∏ p ∈ T.erase 19, (p + 1) := by decide

private lemma case_U_triples :
    ∀ W ∈ U.powersetCard 3,
      2 * (15625 * ∏ p ∈ P5 ∪ W, p) ≤ 19531 * ∏ p ∈ P5 ∪ W, (p + 1) := by decide

private theorem no_solution {n : ℕ} (hn : n < 10 ^ 21) (hodd : Odd n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hno3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 13) (he5 : n.factorization 5 = 6) : False := by
  have hnpos : 0 < n := hodd.pos
  have h5mem : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  set S := n.primeFactors.erase 5 with hSdef
  have hSc : S.card = 12 := by simp [hSdef, card_erase_of_mem h5mem, hcard]
  have hSgt : ∀ p ∈ S, p.Prime ∧ 5 < p := by
    intro p hp
    obtain ⟨hne5, hpm⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hdv := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpr, ?_⟩
    have h2 := hpr.two_le
    have hno2 := hodd.not_two_dvd_nat
    by_contra! hle
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hno2 hdv
    · exact hno3 hdv
    · exact (by decide : ¬ Nat.Prime 4) hpr
    · exact hne5 rfl
  have hSbig : ∀ p ∈ S \ T, p.Prime ∧ 53 ≤ p := by
    intro p hp
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, hgt⟩ := hSgt p hpS
    refine ⟨hpr, ?_⟩
    by_contra! hlt
    have census : ∀ q : Fin 53, q.val.Prime → 5 < q.val → q.val ∈ T := by decide
    exact hpT (census ⟨p, hlt⟩ hpr hgt)
  have hrest : (∏ p ∈ S, p) ≤ ∏ p ∈ S, p ^ n.factorization p := by
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    have hpm := (mem_erase.mp hp).2
    have hpos : 0 < n.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hpm
      omega
    simpa using (Nat.pow_le_pow_right (hSgt p hp).1.pos hpos : p ^ 1 ≤ p ^ n.factorization p)
  have hprod_eq : (∏ p ∈ S, p ^ n.factorization p) * 5 ^ 6 = n := by
    rw [← he5, show (∏ p ∈ S, p ^ n.factorization p) * 5 ^ n.factorization 5 =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p from prod_erase_mul _ _ h5mem]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hnpos.ne'
  have hSprod : (∏ p ∈ S, p) < 64000000000000000 := by
    have hmul : (∏ p ∈ S, p) * 5 ^ 6 ≤ n := by
      rw [← hprod_eq]
      exact Nat.mul_le_mul_right _ hrest
    omega
  have hTp : (∏ p ∈ T, p) = 20496326086283047 := by decide
  have hTle : ∀ p ∈ T, p ≤ 47 := by decide
  have hmem_of_le13 : ∀ q ∈ ({7, 11, 13} : Finset ℕ), q ∈ S := by
    intro q hq
    have hqT : q ∈ T := by
      have : ({7, 11, 13} : Finset ℕ) ⊆ T := by decide
      exact this hq
    have hqle : q ≤ 13 := by
      have : ∀ x ∈ ({7, 11, 13} : Finset ℕ), x ≤ 13 := by decide
      exact this q hq
    by_contra hqS
    have h1 := swap_one hSc (fun p hp => (hSbig p hp).2) (mem_sdiff.mpr ⟨hqT, hqS⟩)
    rw [hTp] at h1
    have hmul : q * ∏ p ∈ S, p ≤ 13 * ∏ p ∈ S, p := Nat.mul_le_mul_right _ hqle
    omega
  have h17 : 17 ∈ S := by
    by_contra h17S
    have h17TS : 17 ∈ T \ S := mem_sdiff.mpr ⟨by decide, h17S⟩
    have hsub : T.erase 17 ⊆ S := by
      intro p hp
      obtain ⟨hp17, hpT⟩ := mem_erase.mp hp
      by_contra hpS
      have h2 := swap_two hSc hSbig h17TS (mem_sdiff.mpr ⟨hpT, hpS⟩) (Ne.symm hp17)
      rw [hTp] at h2
      have hple := hTle p hpT
      have hmul : 17 * p * ∏ x ∈ S, x ≤ 17 * 47 * ∏ x ∈ S, x :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 17 hple)
      omega
    have hc11 : (T.erase 17).card < S.card := by
      rw [hSc]; decide
    exact not_deficient_of_subset hnpos he5 hprim hSdef hsub hc11 case_erase_17
  have h19 : 19 ∈ S := by
    by_contra h19S
    have h19TS : 19 ∈ T \ S := mem_sdiff.mpr ⟨by decide, h19S⟩
    have hsub : T.erase 19 ⊆ S := by
      intro p hp
      obtain ⟨hp19, hpT⟩ := mem_erase.mp hp
      by_contra hpS
      have h2 := swap_two hSc hSbig h19TS (mem_sdiff.mpr ⟨hpT, hpS⟩) (Ne.symm hp19)
      rw [hTp] at h2
      have hple := hTle p hpT
      have hmul : 19 * p * ∏ x ∈ S, x ≤ 19 * 47 * ∏ x ∈ S, x :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 19 hple)
      omega
    have hc11 : (T.erase 19).card < S.card := by
      rw [hSc]; decide
    exact not_deficient_of_subset hnpos he5 hprim hSdef hsub hc11 case_erase_19
  have hP5S : P5 ⊆ S := by
    intro p hp
    simp only [P5, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hmem_of_le13 7 (by decide)
    · exact hmem_of_le13 11 (by decide)
    · exact hmem_of_le13 13 (by decide)
    · exact h17
    · exact h19
  have hle4 := sdiff_card_le_four hSc hSbig hSprod
  have hUT : U ⊆ T := by decide
  have hUS_le : (U \ S).card ≤ 4 :=
    (card_le_card (sdiff_subset_sdiff hUT Subset.rfl)).trans hle4
  have hUc : U.card = 7 := by decide
  have hUinter : 3 ≤ (U ∩ S).card := by
    have hpart := card_sdiff_add_card_inter U S
    omega
  obtain ⟨W, hWsub, hWc⟩ := exists_subset_card_eq hUinter
  have hWU : W ⊆ U := hWsub.trans inter_subset_left
  have hWS : W ⊆ S := hWsub.trans inter_subset_right
  have hWmem : W ∈ U.powersetCard 3 := mem_powersetCard.mpr ⟨hWU, hWc⟩
  have hAS : P5 ∪ W ⊆ S := union_subset hP5S hWS
  have hAcard : (P5 ∪ W).card < S.card := by
    have hP5c : P5.card = 5 := by decide
    have hle := card_union_le P5 W
    omega
  exact not_deficient_of_subset hnpos he5 hprim hSdef hAS hAcard (case_U_triples W hWmem)

end OMA.OddWeirdV5Six

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro n hn hodd _ hprim hno3 hcard he5
  exact False.elim (OMA.OddWeirdV5Six.no_solution hn hodd hprim hno3 hcard he5)
