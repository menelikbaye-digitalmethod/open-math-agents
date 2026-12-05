import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

/-!
# Modular seed-divisor sieve, forced small support primes, and mod-4 exponent split

Reduction `R3` of `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1` (uniformly bounding `min p r`
for distinct primes `p, r ∈ S` with `p * r ∣ 2 ^ a + 1`).

Analyzing `2 ^ a + 1` modulo `3, 5, 7, 11, 13` together with the unitary balance equation
proves five unconditional structural facts before splitting by `a mod 4`:
1. `not_seven_dvd_two_pow_add_one`: `7` never divides `2 ^ a + 1` for any `a`.
2. `seed_prime_mem_S`: Any odd prime `q ∣ 2 ^ a + 1` with `¬ q ∣ c` is forced to lie in `S`.
3. When `Odd a`, `3 ∣ 2 ^ a + 1` and `5 ∤ 2 ^ a + 1`: pairs meeting `3` satisfy `min p r ≤ 3`
   immediately, while every remaining pair satisfies `11 ≤ p`, `11 ≤ r`, `3 * (p * r) ∣ 2 ^ a + 1`,
   and `¬ 3 ∣ c → 3 ∈ S` (`H1`).
4. When `a % 4 = 2`, `5 ∣ 2 ^ a + 1` and `3, 7, 11 ∤ 2 ^ a + 1`: pairs meeting `5` satisfy
   `min p r ≤ 5` immediately, while every remaining pair satisfies `13 ≤ p`, `13 ≤ r`,
   `5 * (p * r) ∣ 2 ^ a + 1`, and `¬ 5 ∣ c → 5 ∈ S` (`H2`).
5. When `a % 4 = 0`, none of `2, 3, 5, 7, 11, 13` divides `2 ^ a + 1`, forcing `17 ≤ p` and
   `17 ≤ r` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4

open scoped BigOperators

/-- Odd exponent branch (`a % 2 = 1`): `3` divides `2 ^ a + 1`, `3 ∈ S` whenever `¬ 3 ∣ c`,
and any non-`3` seed pair satisfies `11 ≤ p, r` and `3 * (p * r) ∣ 2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → (¬ 3 ∣ c → 3 ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → 11 ≤ p → 11 ≤ r →
        3 * (p * r) ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

/-- Singly-even exponent branch (`a % 4 = 2`): `5` divides `2 ^ a + 1`, `5 ∈ S` whenever
`¬ 5 ∣ c`, and any non-`5` seed pair satisfies `13 ≤ p, r` and `5 * (p * r) ∣ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → (¬ 5 ∣ c → 5 ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → 13 ≤ p → 13 ≤ r →
        5 * (p * r) ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

/-- Doubly-even exponent branch (`a % 4 = 0`): all small primes `< 17` are excluded from
`2 ^ a + 1`, forcing `17 ≤ p` and `17 ≤ r`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 0 →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → 17 ≤ p → 17 ≤ r →
        p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

lemma sigma_two_pow_mul_odd {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

lemma seed_prime_mem_S {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqseed : q ∣ 2 ^ a + 1) (hqc : ¬ q ∣ c) :
    q ∈ S := by
  rw [sigma_two_pow_mul_odd ha hc] at hbal
  have hdvd_lhs : q ∣ ((2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) *
      (∏ p ∈ S, (1 + p)) := (hqseed.mul_right _).mul_right _
  rw [hbal] at hdvd_lhs
  have hcop2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hcopc : Nat.Coprime q c := hq.coprime_iff_not_dvd.mpr hqc
  have hcop : Nat.Coprime q (2 * (2 ^ a * c)) :=
    hcop2.mul_right ((hcop2.pow_right a).mul_right hcopc)
  have hdvd_prod : q ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hdvd_lhs
  obtain ⟨x, hxS, hqx⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd_prod
  have hxeq : q = x := (Nat.prime_dvd_prime_iff_eq hq (hS x hxS).1).mp hqx
  exact hxeq ▸ hxS

lemma two_pow_mod_three (k : ℕ) :
    2 ^ (2 * k) % 3 = 1 ∧ 2 ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
    have h2 : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
    omega

lemma three_dvd_two_pow_add_one_iff (a : ℕ) : 3 ∣ 2 ^ a + 1 ↔ Odd a := by
  rw [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  have h := two_pow_mod_three (a / 2)
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha0 | ha1
  · have heq : a = 2 * (a / 2) := by omega
    rw [heq]; omega
  · have heq : a = 2 * (a / 2) + 1 := by omega
    rw [heq]; omega

lemma two_pow_mod_five (k : ℕ) :
    2 ^ (4 * k) % 5 = 1 ∧ 2 ^ (4 * k + 1) % 5 = 2 ∧
      2 ^ (4 * k + 2) % 5 = 4 ∧ 2 ^ (4 * k + 3) % 5 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; ring
    have h1 : 2 ^ (4 * (k + 1) + 1) = 16 * 2 ^ (4 * k + 1) := by
      rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega, pow_add]; ring
    have h2 : 2 ^ (4 * (k + 1) + 2) = 16 * 2 ^ (4 * k + 2) := by
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add]; ring
    have h3 : 2 ^ (4 * (k + 1) + 3) = 16 * 2 ^ (4 * k + 3) := by
      rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, pow_add]; ring
    omega

lemma five_dvd_two_pow_add_one_iff (a : ℕ) : 5 ∣ 2 ^ a + 1 ↔ a % 4 = 2 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := two_pow_mod_five (a / 4)
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · have heq : a = 4 * (a / 4) := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 1 := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 2 := by omega
    rw [heq]; omega
  · have heq : a = 4 * (a / 4) + 3 := by omega
    rw [heq]; omega

lemma two_pow_mod_seven (k : ℕ) :
    2 ^ (3 * k) % 7 = 1 ∧ 2 ^ (3 * k + 1) % 7 = 2 ∧ 2 ^ (3 * k + 2) % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : 2 ^ (3 * (k + 1)) = 8 * 2 ^ (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]; ring
    have h1 : 2 ^ (3 * (k + 1) + 1) = 8 * 2 ^ (3 * k + 1) := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]; ring
    have h2 : 2 ^ (3 * (k + 1) + 2) = 8 * 2 ^ (3 * k + 2) := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, pow_add]; ring
    omega

theorem not_seven_dvd_two_pow_add_one (a : ℕ) : ¬ 7 ∣ 2 ^ a + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := two_pow_mod_seven (a / 3)
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h0 | h1 | h2
  · have heq : a = 3 * (a / 3) := by omega
    rw [heq]; omega
  · have heq : a = 3 * (a / 3) + 1 := by omega
    rw [heq]; omega
  · have heq : a = 3 * (a / 3) + 2 := by omega
    rw [heq]; omega

lemma four_pow_mod_eleven (k : ℕ) :
    4 ^ (5 * k) % 11 = 1 ∧ 4 ^ (5 * k + 1) % 11 = 4 ∧ 4 ^ (5 * k + 2) % 11 = 5 ∧
      4 ^ (5 * k + 3) % 11 = 9 ∧ 4 ^ (5 * k + 4) % 11 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : 4 ^ (5 * (k + 1)) = 1024 * 4 ^ (5 * k) := by
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, pow_add]; ring
    have h1 : 4 ^ (5 * (k + 1) + 1) = 1024 * 4 ^ (5 * k + 1) := by
      rw [show 5 * (k + 1) + 1 = (5 * k + 1) + 5 by omega, pow_add]; ring
    have h2 : 4 ^ (5 * (k + 1) + 2) = 1024 * 4 ^ (5 * k + 2) := by
      rw [show 5 * (k + 1) + 2 = (5 * k + 2) + 5 by omega, pow_add]; ring
    have h3 : 4 ^ (5 * (k + 1) + 3) = 1024 * 4 ^ (5 * k + 3) := by
      rw [show 5 * (k + 1) + 3 = (5 * k + 3) + 5 by omega, pow_add]; ring
    have h4 : 4 ^ (5 * (k + 1) + 4) = 1024 * 4 ^ (5 * k + 4) := by
      rw [show 5 * (k + 1) + 4 = (5 * k + 4) + 5 by omega, pow_add]; ring
    omega

lemma not_eleven_dvd_of_even {a : ℕ} (ha : a % 2 = 0) : ¬ 11 ∣ 2 ^ a + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  set m := a / 2
  have ha_eq : a = 2 * m := by omega
  rw [ha_eq, pow_mul]
  change (4 ^ m + 1) % 11 ≠ 0
  have h := four_pow_mod_eleven (m / 5)
  rcases (show m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 by omega) with
    h0 | h1 | h2 | h3 | h4
  · have hm : m = 5 * (m / 5) := by omega
    rw [hm]; omega
  · have hm : m = 5 * (m / 5) + 1 := by omega
    rw [hm]; omega
  · have hm : m = 5 * (m / 5) + 2 := by omega
    rw [hm]; omega
  · have hm : m = 5 * (m / 5) + 3 := by omega
    rw [hm]; omega
  · have hm : m = 5 * (m / 5) + 4 := by omega
    rw [hm]; omega

lemma sixteen_pow_mod_thirteen (k : ℕ) :
    16 ^ (3 * k) % 13 = 1 ∧ 16 ^ (3 * k + 1) % 13 = 3 ∧ 16 ^ (3 * k + 2) % 13 = 9 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : 16 ^ (3 * (k + 1)) = 4096 * 16 ^ (3 * k) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]; ring
    have h1 : 16 ^ (3 * (k + 1) + 1) = 4096 * 16 ^ (3 * k + 1) := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, pow_add]; ring
    have h2 : 16 ^ (3 * (k + 1) + 2) = 4096 * 16 ^ (3 * k + 2) := by
      rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, pow_add]; ring
    omega

lemma not_thirteen_dvd_of_mod_four_zero {a : ℕ} (ha : a % 4 = 0) : ¬ 13 ∣ 2 ^ a + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  set m := a / 4
  have ha_eq : a = 4 * m := by omega
  rw [ha_eq, pow_mul]
  change (16 ^ m + 1) % 13 ≠ 0
  have h := sixteen_pow_mod_thirteen (m / 3)
  rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h0 | h1 | h2
  · have hm : m = 3 * (m / 3) := by omega
    rw [hm]; omega
  · have hm : m = 3 * (m / 3) + 1 := by omega
    rw [hm]; omega
  · have hm : m = 3 * (m / 3) + 2 := by omega
    rw [hm]; omega

lemma not_two_dvd_two_pow_add_one {a : ℕ} (ha : 0 < a) : ¬ 2 ∣ 2 ^ a + 1 := by
  have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  intro h
  have h1 : 2 ∣ 1 := (Nat.dvd_add_iff_right hd).mpr h
  omega

lemma eleven_le_of_seed_prime_odd {a q : ℕ} (ha : 0 < a) (hodd : Odd a)
    (hq : q.Prime) (hq3 : q ≠ 3) (hqd : q ∣ 2 ^ a + 1) : 11 ≤ q := by
  have hq_ge2 := hq.two_le
  have h2 : q ≠ 2 := fun e => not_two_dvd_two_pow_add_one ha (e ▸ hqd)
  have h5 : q ≠ 5 := by
    intro e
    have h5d : 5 ∣ 2 ^ a + 1 := e ▸ hqd
    have ha4 := (five_dvd_two_pow_add_one_iff a).mp h5d
    rw [Nat.odd_iff] at hodd
    omega
  have h7 : q ≠ 7 := fun e => not_seven_dvd_two_pow_add_one a (e ▸ hqd)
  by_contra hlt
  interval_cases q <;> first | contradiction | (norm_num at hq)

lemma thirteen_le_of_seed_prime_mod_four_two {a q : ℕ} (ha : 0 < a) (ha4 : a % 4 = 2)
    (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ a + 1) : 13 ≤ q := by
  have hq_ge2 := hq.two_le
  have h2 : q ≠ 2 := fun e => not_two_dvd_two_pow_add_one ha (e ▸ hqd)
  have h3 : q ≠ 3 := by
    intro e
    have hodd := (three_dvd_two_pow_add_one_iff a).mp (e ▸ hqd)
    rw [Nat.odd_iff] at hodd
    omega
  have h7 : q ≠ 7 := fun e => not_seven_dvd_two_pow_add_one a (e ▸ hqd)
  have h11 : q ≠ 11 := fun e => not_eleven_dvd_of_even (by omega) (e ▸ hqd)
  by_contra hlt
  interval_cases q <;> first | contradiction | (norm_num at hq)

lemma seventeen_le_of_seed_prime_mod_four_zero {a q : ℕ} (ha : 0 < a) (ha4 : a % 4 = 0)
    (hq : q.Prime) (hqd : q ∣ 2 ^ a + 1) : 17 ≤ q := by
  have hq_ge2 := hq.two_le
  have h2 : q ≠ 2 := fun e => not_two_dvd_two_pow_add_one ha (e ▸ hqd)
  have h3 : q ≠ 3 := by
    intro e
    have hodd := (three_dvd_two_pow_add_one_iff a).mp (e ▸ hqd)
    rw [Nat.odd_iff] at hodd
    omega
  have h5 : q ≠ 5 := by
    intro e
    have h5d := (five_dvd_two_pow_add_one_iff a).mp (e ▸ hqd)
    omega
  have h7 : q ≠ 7 := fun e => not_seven_dvd_two_pow_add_one a (e ▸ hqd)
  have h11 : q ≠ 11 := fun e => not_eleven_dvd_of_even (by omega) (e ▸ hqd)
  have h13 : q ≠ 13 := fun e => not_thirteen_dvd_of_mod_four_zero ha4 (e ▸ hqd)
  by_contra hlt
  interval_cases q <;> first | contradiction | (norm_num at hq)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B1, hB1⟩ := h1 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  obtain ⟨B3, hB3⟩ := h3 c hc hpow
  refine ⟨max 5 (max B1 (max B2 B3)), ?_⟩
  intro a S b u ha hcard hsub hS hbal p r hp hr hpr hpS hrS hne
  have ha0 : 0 < a := by omega
  have hp_seed : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  rcases (show a % 2 = 1 ∨ a % 4 = 2 ∨ a % 4 = 0 by omega) with ha_odd_mod | ha4_2 | ha4_0
  · have hodd : Odd a := Nat.odd_iff.mpr ha_odd_mod
    have h3seed : 3 ∣ 2 ^ a + 1 := (three_dvd_two_pow_add_one_iff a).mpr hodd
    by_cases h3pr : p = 3 ∨ r = 3
    · rcases h3pr with rfl | rfl
      · exact le_trans (min_le_left 3 r) (le_trans (by decide : 3 ≤ 5) (le_max_left _ _))
      · exact le_trans (min_le_right p 3) (le_trans (by decide : 3 ≤ 5) (le_max_left _ _))
    · push_neg at h3pr
      obtain ⟨hp3, hr3⟩ := h3pr
      have hp11 : 11 ≤ p := eleven_le_of_seed_prime_odd ha0 hodd hp hp3 hp_seed
      have hr11 : 11 ≤ r := eleven_le_of_seed_prime_odd ha0 hodd hr hr3 hr_seed
      have hcop3 : Nat.Coprime 3 (p * r) :=
        ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp3)).mul_right
          ((Nat.coprime_primes (by decide) hr).mpr (Ne.symm hr3))
      have h3pr_dvd : 3 * (p * r) ∣ 2 ^ a + 1 := hcop3.mul_dvd_of_dvd_of_dvd h3seed hpr
      have h3mem : ¬ 3 ∣ c → 3 ∈ S := fun hnc =>
        seed_prime_mem_S ha0 hc hS hbal (by decide) (by decide) h3seed hnc
      have hb := hB1 a S ha hodd h3mem hcard hsub hS hbal p r hp hr hp11 hr11 h3pr_dvd hpS hrS hne
      exact le_trans hb (le_trans (le_max_left B1 _) (le_max_right 5 _))
  · have h5seed : 5 ∣ 2 ^ a + 1 := (five_dvd_two_pow_add_one_iff a).mpr ha4_2
    by_cases h5pr : p = 5 ∨ r = 5
    · rcases h5pr with rfl | rfl
      · exact le_trans (min_le_left 5 r) (le_max_left _ _)
      · exact le_trans (min_le_right p 5) (le_max_left _ _)
    · push_neg at h5pr
      obtain ⟨hp5, hr5⟩ := h5pr
      have hp13 : 13 ≤ p := thirteen_le_of_seed_prime_mod_four_two ha0 ha4_2 hp hp5 hp_seed
      have hr13 : 13 ≤ r := thirteen_le_of_seed_prime_mod_four_two ha0 ha4_2 hr hr5 hr_seed
      have hcop5 : Nat.Coprime 5 (p * r) :=
        ((Nat.coprime_primes (by decide) hp).mpr (Ne.symm hp5)).mul_right
          ((Nat.coprime_primes (by decide) hr).mpr (Ne.symm hr5))
      have h5pr_dvd : 5 * (p * r) ∣ 2 ^ a + 1 := hcop5.mul_dvd_of_dvd_of_dvd h5seed hpr
      have h5mem : ¬ 5 ∣ c → 5 ∈ S := fun hnc =>
        seed_prime_mem_S ha0 hc hS hbal (by decide) (by decide) h5seed hnc
      have hb := hB2 a S ha ha4_2 h5mem hcard hsub hS hbal p r hp hr hp13 hr13 h5pr_dvd hpS hrS hne
      exact le_trans hb (le_trans (le_max_left B2 B3) (le_trans (le_max_right B1 _) (le_max_right 5 _)))
  · have hp17 : 17 ≤ p := seventeen_le_of_seed_prime_mod_four_zero ha0 ha4_0 hp hp_seed
    have hr17 : 17 ≤ r := seventeen_le_of_seed_prime_mod_four_zero ha0 ha4_0 hr hr_seed
    have hb := hB3 a S ha ha4_0 hcard hsub hS hbal p r hp hr hp17 hr17 hpr hpS hrS hne
    exact le_trans hb (le_trans (le_max_right B2 B3) (le_trans (le_max_right B1 _) (le_max_right 5 _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4
