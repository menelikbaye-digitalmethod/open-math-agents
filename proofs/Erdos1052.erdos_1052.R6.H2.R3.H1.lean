import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3
import Mathlib.Tactic

/-!
# Proof of Erdos1052.erdos_1052.R6.H2.R3.H1

Subbarao–Warren classification of unitary perfect numbers with at most four distinct prime factors:
any unitary perfect number `n` with `n.primeFactors.card ≤ 4` is `6`, `60`, or `90` (in particular,
no unitary perfect number has `n.primeFactors.card = 4`).
-/

namespace ProofErdos1052R6H2R1H1

open scoped BigOperators
open Finset OMA.R_Erdos1052_erdos_1052_R6_H2_R3

private lemma part_ge_two (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have hpP := (Nat.mem_primeFactors.mp hp).1
  have hne : n.factorization p ≠ 0 :=
    (Nat.Prime.factorization_pos_of_dvd hpP (Nat.mem_primeFactors.mp hp).2.2
      (Nat.mem_primeFactors.mp hp).2.1).ne'
  have h1 := Nat.one_lt_pow hne hpP.one_lt
  omega

private lemma part_coprime (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1 hne

private lemma odd_of_coprime_two {x : ℕ} (hc : Nat.Coprime 2 x) : x % 2 = 1 := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at hc
  omega

private lemma odd_of_coprime_four {x : ℕ} (hc : Nat.Coprime 4 x) : x % 2 = 1 := by
  have hc2 : Nat.Coprime 2 x := hc.coprime_dvd_left (by decide : 2 ∣ 4)
  exact odd_of_coprime_two hc2

private lemma mul4_le {x1 y1 x2 y2 x3 y3 x4 y4 : ℕ}
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) :
    x1 * x2 * x3 * x4 ≤ y1 * y2 * y3 * y4 :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4

private lemma mul3_le {x1 y1 x2 y2 x3 y3 : ℕ}
    (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) :
    x1 * x2 * x3 ≤ y1 * y2 * y3 :=
  Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

private lemma upc_two (a b : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (h : (1 + a) * (1 + b) = 2 * (a * b)) : a * b = 6 := by
  have ha2 : a ≤ 2 := by
    by_contra! hh
    have h1 : 3 * (1 + a) ≤ 4 * a := by omega
    have h2 : 4 * (1 + b) ≤ 5 * b := by omega
    have hm := Nat.mul_le_mul h1 h2
    have hpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    nlinarith
  interval_cases a
  have hb3 : b = 3 := by omega
  subst hb3
  rfl

private lemma upc_three (a b c : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcab : Nat.Coprime a b)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have hpos_abc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hpos_bc : 0 < b * c := Nat.mul_pos (by omega) (by omega)
  have ha3 : a ≤ 3 := by
    by_contra! hh
    have h1 : 4 * (1 + a) ≤ 5 * a := by omega
    have h2 : 5 * (1 + b) ≤ 6 * b := by omega
    have h3 : 6 * (1 + c) ≤ 7 * c := by omega
    have hm := mul3_le h1 h2 h3
    have hring : 4 * (1 + a) * (5 * (1 + b)) * (6 * (1 + c)) =
        120 * ((1 + a) * (1 + b) * (1 + c)) := by ring
    have hring2 : 5 * a * (6 * b) * (7 * c) = 210 * (a * b * c) := by ring
    rw [hring, hring2, h] at hm
    omega
  interval_cases a
  · have hb_odd : b % 2 = 1 := odd_of_coprime_two hcab
    have hb5 : b ≤ 5 := by
      by_contra! hh
      have hb7 : 7 ≤ b := by omega
      have hc8 : 8 ≤ c := by omega
      have h1 : 7 * (1 + b) ≤ 8 * b := by omega
      have h2 : 8 * (1 + c) ≤ 9 * c := by omega
      have hm := Nat.mul_le_mul h1 h2
      have hring1 : 7 * (1 + b) * (8 * (1 + c)) = 56 * ((1 + b) * (1 + c)) := by ring
      have hring2 : 8 * b * (9 * c) = 72 * (b * c) := by ring
      rw [hring1, hring2] at hm
      have heq : 3 * ((1 + b) * (1 + c)) = 4 * (b * c) := by linarith
      omega
    interval_cases b
    · have : 3 * 4 * (1 + c) = 2 * (2 * 3 * c) := h
      omega
    · norm_num at hcab
    · have hc9 : c = 9 := by omega
      subst hc9
      right; norm_num
  · have hb4 : b ≤ 4 := by
      by_contra! hh
      have h1 : 5 * (1 + b) ≤ 6 * b := by omega
      have h2 : 6 * (1 + c) ≤ 7 * c := by omega
      have hm := Nat.mul_le_mul h1 h2
      have hring1 : 5 * (1 + b) * (6 * (1 + c)) = 30 * ((1 + b) * (1 + c)) := by ring
      have hring2 : 6 * b * (7 * c) = 42 * (b * c) := by ring
      rw [hring1, hring2] at hm
      have heq : 2 * ((1 + b) * (1 + c)) = 3 * (b * c) := by linarith
      omega
    interval_cases b
    have hc5 : c = 5 := by omega
    subst hc5
    left; norm_num

private lemma upc_four_false (a b c d : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcab : Nat.Coprime a b) (hcac : Nat.Coprime a c) (hcad : Nat.Coprime a d)
    (hcbc : Nat.Coprime b c) (hcbd : Nat.Coprime b d)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) = 2 * (a * b * c * d)) : False := by
  have hpos_abcd : 0 < a * b * c * d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hpos_bcd : 0 < b * c * d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hpos_cd : 0 < c * d := Nat.mul_pos (by omega) (by omega)
  have ha4 : a ≤ 4 := by
    by_contra! hh
    have h1 : 5 * (1 + a) ≤ 6 * a := by omega
    have h2 : 6 * (1 + b) ≤ 7 * b := by omega
    have h3 : 7 * (1 + c) ≤ 8 * c := by omega
    have h4 : 8 * (1 + d) ≤ 9 * d := by omega
    have hm := mul4_le h1 h2 h3 h4
    have hr1 : 5 * (1 + a) * (6 * (1 + b)) * (7 * (1 + c)) * (8 * (1 + d)) =
        1680 * ((1 + a) * (1 + b) * (1 + c) * (1 + d)) := by ring
    have hr2 : 6 * a * (7 * b) * (8 * c) * (9 * d) = 3024 * (a * b * c * d) := by ring
    rw [hr1, hr2, h] at hm
    omega
  interval_cases a
  · have hb_odd : b % 2 = 1 := odd_of_coprime_two hcab
    have hc_odd : c % 2 = 1 := odd_of_coprime_two hcac
    have hd_odd : d % 2 = 1 := odd_of_coprime_two hcad
    have heq2 : 3 * ((1 + b) * (1 + c) * (1 + d)) = 4 * (b * c * d) := by linarith
    have hb7 : b ≤ 7 := by
      by_contra! hh
      have hb9 : 9 ≤ b := by omega
      have hc11 : 11 ≤ c := by omega
      have hd13 : 13 ≤ d := by omega
      have h1 : 9 * (1 + b) ≤ 10 * b := by omega
      have h2 : 11 * (1 + c) ≤ 12 * c := by omega
      have h3 : 13 * (1 + d) ≤ 14 * d := by omega
      have hm := mul3_le h1 h2 h3
      have hr1 : 9 * (1 + b) * (11 * (1 + c)) * (13 * (1 + d)) =
          1287 * ((1 + b) * (1 + c) * (1 + d)) := by ring
      have hr2 : 10 * b * (12 * c) * (14 * d) = 1680 * (b * c * d) := by ring
      rw [hr1, hr2] at hm
      omega
    interval_cases b
    · have : 3 * (4 * (1 + c) * (1 + d)) = 4 * (3 * c * d) := by linarith
      nlinarith
    · norm_num at hcab
    · have heq25 : 9 * ((1 + c) * (1 + d)) = 10 * (c * d) := by linarith
      have hc17 : c ≤ 17 := by
        by_contra! hh
        have hc19 : 19 ≤ c := by omega
        have hd21 : 21 ≤ d := by omega
        have h1 : 19 * (1 + c) ≤ 20 * c := by omega
        have h2 : 21 * (1 + d) ≤ 22 * d := by omega
        have hm := Nat.mul_le_mul h1 h2
        have hr1 : 19 * (1 + c) * (21 * (1 + d)) = 399 * ((1 + c) * (1 + d)) := by ring
        have hr2 : 20 * c * (22 * d) = 440 * (c * d) := by ring
        rw [hr1, hr2] at hm
        omega
      interval_cases c
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hd54 : d = 54 := by omega
        subst hd54; norm_num at hcad
      · omega
      · omega
      · omega
      · norm_num at hcbc
      · omega
      · omega
    · norm_num at hcab
    · have heq27 : 6 * ((1 + c) * (1 + d)) = 7 * (c * d) := by linarith
      have hc11 : c ≤ 11 := by
        by_contra! hh
        have hc13 : 13 ≤ c := by omega
        have hd15 : 15 ≤ d := by omega
        have h1 : 13 * (1 + c) ≤ 14 * c := by omega
        have h2 : 15 * (1 + d) ≤ 16 * d := by omega
        have hm := Nat.mul_le_mul h1 h2
        have hr1 : 13 * (1 + c) * (15 * (1 + d)) = 195 * ((1 + c) * (1 + d)) := by ring
        have hr2 : 14 * c * (16 * d) = 224 * (c * d) := by ring
        rw [hr1, hr2] at hm
        omega
      interval_cases c
      · omega
      · have hd20 : d = 20 := by omega
        subst hd20; norm_num at hcad
      · omega
      · omega
  · have heq3 : 2 * ((1 + b) * (1 + c) * (1 + d)) = 3 * (b * c * d) := by linarith
    have hb6 : b ≤ 6 := by
      by_contra! hh
      have hc8 : 8 ≤ c := by omega
      have hd9 : 9 ≤ d := by omega
      have h1 : 7 * (1 + b) ≤ 8 * b := by omega
      have h2 : 8 * (1 + c) ≤ 9 * c := by omega
      have h3 : 9 * (1 + d) ≤ 10 * d := by omega
      have hm := mul3_le h1 h2 h3
      have hr1 : 7 * (1 + b) * (8 * (1 + c)) * (9 * (1 + d)) =
          504 * ((1 + b) * (1 + c) * (1 + d)) := by ring
      have hr2 : 8 * b * (9 * c) * (10 * d) = 720 * (b * c * d) := by ring
      rw [hr1, hr2] at hm
      omega
    interval_cases b
    · have heq34 : 5 * ((1 + c) * (1 + d)) = 6 * (c * d) := by linarith
      have hc10 : c ≤ 10 := by
        by_contra! hh
        have hd12 : 12 ≤ d := by omega
        have h1 : 11 * (1 + c) ≤ 12 * c := by omega
        have h2 : 12 * (1 + d) ≤ 13 * d := by omega
        have hm := Nat.mul_le_mul h1 h2
        have hr1 : 11 * (1 + c) * (12 * (1 + d)) = 132 * ((1 + c) * (1 + d)) := by ring
        have hr2 : 12 * c * (13 * d) = 156 * (c * d) := by ring
        rw [hr1, hr2] at hm
        omega
      interval_cases c
      · omega
      · norm_num at hcac
      · have hd20 : d = 20 := by omega
        subst hd20; norm_num at hcbd
      · norm_num at hcbc
      · norm_num at hcac
      · norm_num at hcbc
    · have heq35 : 4 * ((1 + c) * (1 + d)) = 5 * (c * d) := by linarith
      have hc8 : c ≤ 8 := by
        by_contra! hh
        have hd10 : 10 ≤ d := by omega
        have h1 : 9 * (1 + c) ≤ 10 * c := by omega
        have h2 : 10 * (1 + d) ≤ 11 * d := by omega
        have hm := Nat.mul_le_mul h1 h2
        have hr1 : 9 * (1 + c) * (10 * (1 + d)) = 90 * ((1 + c) * (1 + d)) := by ring
        have hr2 : 10 * c * (11 * d) = 110 * (c * d) := by ring
        rw [hr1, hr2] at hm
        omega
      interval_cases c
      · norm_num at hcac
      · omega
      · have hd9 : d = 9 := by omega
        subst hd9; norm_num at hcad
    · norm_num at hcab
  · have hb_odd : b % 2 = 1 := odd_of_coprime_four hcab
    have hc_odd : c % 2 = 1 := odd_of_coprime_four hcac
    have hd_odd : d % 2 = 1 := odd_of_coprime_four hcad
    have hb5 : 5 ≤ b := by omega
    have hc7 : 7 ≤ c := by omega
    have hd9 : 9 ≤ d := by omega
    have h1 : 5 * (1 + b) ≤ 6 * b := by omega
    have h2 : 7 * (1 + c) ≤ 8 * c := by omega
    have h3 : 9 * (1 + d) ≤ 10 * d := by omega
    have hm := mul3_le h1 h2 h3
    have hr1 : 5 * (1 + b) * (7 * (1 + c)) * (9 * (1 + d)) =
        63 * (5 * (1 + b) * (1 + c) * (1 + d)) := by ring
    have hr2 : 6 * b * (8 * c) * (10 * d) = 480 * (b * c * d) := by ring
    rw [hr1, hr2] at hm
    have heq4 : 5 * (1 + b) * (1 + c) * (1 + d) = 8 * (b * c * d) := by linarith
    rw [heq4] at hm
    omega

private lemma pop_min {S : Finset ℕ} (hpos : 0 < S.card) :
    ∃ m : ℕ, m ∈ S ∧ (∀ x ∈ S.erase m, m < x) ∧ (S.erase m).card = S.card - 1 ∧
      S = insert m (S.erase m) := by
  have hne : S.Nonempty := Finset.card_pos.mp hpos
  let m := S.min' hne
  have hm : m ∈ S := Finset.min'_mem S hne
  refine ⟨m, hm, ?_, Finset.card_erase_of_mem hm, (Finset.insert_erase hm).symm⟩
  intro x hx
  obtain ⟨hx_ne, hxS⟩ := Finset.mem_erase.mp hx
  exact lt_of_le_of_ne (Finset.min'_le S x hxS) hx_ne.symm

theorem prove_h1 : OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H1 := by
  intro n hn _h3 hcard
  have hbal := upc_formula hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hf_inj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq heq
    by_contra hpq
    have hc := part_coprime n p q hp hq hpq
    dsimp only [f] at heq
    rw [heq, Nat.coprime_self] at hc
    have hge := part_ge_two n q hq
    omega
  let S : Finset ℕ := n.primeFactors.image f
  have hScard : S.card = n.primeFactors.card := Finset.card_image_of_injOn hf_inj
  have hS_prod : ∏ x ∈ S, x = n := by
    rw [Finset.prod_image hf_inj]
    exact hnp.symm
  have hS_bal : ∏ x ∈ S, (1 + x) = 2 * n := by
    rw [Finset.prod_image hf_inj]
    exact hbal
  have hS_ge2 : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact part_ge_two n p hp
  have hS_cop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact part_coprime n p q hp hq (fun h => hxy (congrArg f h))
  have hScard_le : S.card ≤ 4 := hScard.trans_le hcard
  interval_cases hk : S.card
  · rw [Finset.card_eq_zero.mp hk, Finset.prod_empty] at hS_bal
    omega
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hk
    have ha2 : 2 ≤ a := hS_ge2 a (by rw [ha_eq]; exact Finset.mem_singleton_self a)
    rw [ha_eq, Finset.prod_singleton] at hS_prod hS_bal
    omega
  · obtain ⟨a, haS, ha_lt, h1c, hSeq⟩ := pop_min (by omega : 0 < S.card)
    rw [hk] at h1c
    obtain ⟨b, hb1⟩ := Finset.card_eq_one.mp h1c
    have hab : a < b := ha_lt b (by rw [hb1]; simp)
    have ha2 : 2 ≤ a := hS_ge2 a haS
    have hanot : a ∉ ({b} : Finset ℕ) := by simp [hab.ne]
    rw [hSeq, hb1, Finset.prod_insert hanot, Finset.prod_singleton] at hS_prod hS_bal
    left
    rw [← hS_prod]
    exact upc_two a b ha2 hab (by rw [hS_bal, ← hS_prod])
  · obtain ⟨a, haS, ha_lt, h1c, hSeq⟩ := pop_min (by omega : 0 < S.card)
    rw [hk] at h1c
    obtain ⟨b, hbS1, hb_lt, h2c, hS1eq⟩ := pop_min (by omega : 0 < (S.erase a).card)
    rw [h1c] at h2c
    obtain ⟨c, hc2⟩ := Finset.card_eq_one.mp h2c
    have hcS1 : c ∈ S.erase a := by rw [hS1eq, hc2]; simp
    have hab : a < b := ha_lt b hbS1
    have hbc : b < c := hb_lt c (by rw [hc2]; simp)
    have hbS : b ∈ S := Finset.erase_subset a S hbS1
    have hcab : Nat.Coprime a b := hS_cop a haS b hbS hab.ne
    have hanot : a ∉ insert b ({c} : Finset ℕ) := by simp [hab.ne, (hab.trans hbc).ne]
    have hbnot : b ∉ ({c} : Finset ℕ) := by simp [hbc.ne]
    rw [hSeq, hS1eq, hc2, Finset.prod_insert hanot, Finset.prod_insert hbnot,
      Finset.prod_singleton] at hS_prod hS_bal
    have h3 := upc_three a b c (hS_ge2 a haS) hab hbc hcab
      (by linarith [hS_bal, hS_prod])
    have hn_eq : n = a * b * c := by linarith [hS_prod]
    rw [hn_eq]
    rcases h3 with h | h
    · right; left; exact h
    · right; right; exact h
  · exfalso
    obtain ⟨a, haS, ha_lt, h1c, hSeq⟩ := pop_min (by omega : 0 < S.card)
    rw [hk] at h1c
    obtain ⟨b, hbS1, hb_lt, h2c, hS1eq⟩ := pop_min (by omega : 0 < (S.erase a).card)
    rw [h1c] at h2c
    obtain ⟨c, hcS2, hc_lt, h3c, hS2eq⟩ := pop_min (by omega : 0 < ((S.erase a).erase b).card)
    rw [h2c] at h3c
    obtain ⟨d, hd3⟩ := Finset.card_eq_one.mp h3c
    have hdS2 : d ∈ (S.erase a).erase b := by rw [hS2eq, hd3]; simp
    have hcS1 : c ∈ S.erase a := Finset.erase_subset b _ hcS2
    have hdS1 : d ∈ S.erase a := Finset.erase_subset b _ hdS2
    have hbS : b ∈ S := Finset.erase_subset a S hbS1
    have hcS : c ∈ S := Finset.erase_subset a S hcS1
    have hdS : d ∈ S := Finset.erase_subset a S hdS1
    have hab : a < b := ha_lt b hbS1
    have hbc : b < c := hb_lt c hcS2
    have hcd : c < d := hc_lt d (by rw [hd3]; simp)
    have hanot : a ∉ insert b (insert c ({d} : Finset ℕ)) := by
      simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
    have hbnot : b ∉ insert c ({d} : Finset ℕ) := by simp [hbc.ne, (hbc.trans hcd).ne]
    have hcnot : c ∉ ({d} : Finset ℕ) := by simp [hcd.ne]
    rw [hSeq, hS1eq, hS2eq, hd3, Finset.prod_insert hanot, Finset.prod_insert hbnot,
      Finset.prod_insert hcnot, Finset.prod_singleton] at hS_prod hS_bal
    exact upc_four_false a b c d (hS_ge2 a haS) hab hbc hcd
      (hS_cop a haS b hbS hab.ne)
      (hS_cop a haS c hcS (hab.trans hbc).ne)
      (hS_cop a haS d hdS ((hab.trans hbc).trans hcd).ne)
      (hS_cop b hbS c hcS hbc.ne)
      (hS_cop b hbS d hdS (hbc.trans hcd).ne)
      (by linarith [hS_bal, hS_prod])

end ProofErdos1052R6H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H1 :=
  ProofErdos1052R6H2R1H1.prove_h1
