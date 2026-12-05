import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H2
-- Credit: @q1003107576-commits

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H2.R1`.

Splits the 2-adic valuation of `n.factorization 17` (`2 | n.factorization 17`) into four exhaustive
branches (`e % 4 = 2`, `e % 8 = 4`, `e % 16 = 8`, `16 | e`):
- Branch H1 (`e % 4 = 2`): forces `5, 29 ∈ S` (upgrading `5 ≤ S.card`), proves `¬ 5, 29 ∣ 2^a+1`
  and `¬ 5, 29 ∣ 1+65537^e65`, and derives LTE second-supplier witnesses for `5` and `29`.
- Branch H2 (`e % 8 = 4`): forces `41761 ∣ n`, cascades `1+41761 = 2*7*19*157` if `41761 ∉ S` and
  `1+19 = 2^2*5` if `19 ∉ S`, upgrading `4 ≤ S.card`, plus LTE 17-adic excess `≥ 3`.
- Branch H3 (`e % 16 = 8`): forces `18913 ∣ n` and `184417 ∣ n`, cascades `1+18913 = 2*7^2*193`
  and `1+184417 = 2*13*41*173`, unconditionally upgrading `5 ≤ S.card`, plus LTE 17-adic excess `≥ 7`.
- Branch H4 (`16 ∣ e`): forces `257, 1801601 ∈ S`, `52548582913 ∣ n`, `5 ≤ S.card` on `e % 32 = 16`,
  `1409, 165569 ∈ S`, `5 ≤ S.card` on `e % 64 = 32`, infinite 2-adic companion prime
  `r ∣ 17^(2^t) + 1` with `2^(t+1) ∣ r - 1` for all `t ≥ 4`, plus LTE 17-adic excess `≥ 15`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2
  (lucas_ne_one lprime_1409 factorization_two_mul_sum factorization_one_add_pow_self_zero
   dvd_pow_add_one_lift dvd_pow_add_one_of_zmod not_sq_dvd_pow_add_one_of_zmod)
open Erdos1052FermatFour (fermat_four_prime)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S ∧ 542584411746660593 ∈ S ∧ 2 ∣ n.factorization 17 ∧ ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 17 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    n.factorization 17 % 4 = 2 →
    5 ∈ S ∧ 29 ∈ S ∧ 2 ∣ n.factorization 5 ∧ 2 ∣ n.factorization 29 ∧
      ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 ∧
      ¬ 29 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 29 ∣ 1 + 65537 ^ n.factorization 65537 →
    (¬ 5 ∣ n.factorization 17 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r) →
    (¬ 29 ∣ n.factorization 17 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 29 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 29 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 4 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S ∧ 542584411746660593 ∈ S ∧ 2 ∣ n.factorization 17 ∧ ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 17 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    n.factorization 17 % 8 = 4 →
    41761 ∣ n ∧ (41761 ∈ S ∨ (n.factorization 41761 = 1 ∧ 7 ∣ n ∧ 19 ∣ n ∧ 157 ∣ n ∧ (19 ∈ S ∨ 5 ∈ S))) →
    (¬ 17 ∣ n.factorization 65537 →
      3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
        (1 + r ^ n.factorization r).factorization 17) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S ∧ 542584411746660593 ∈ S ∧ 2 ∣ n.factorization 17 ∧ ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 17 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    n.factorization 17 % 16 = 8 →
    18913 ∣ n ∧ 184417 ∣ n ∧
      (18913 ∈ S ∨ (n.factorization 18913 = 1 ∧ 7 ∈ S ∧ 193 ∣ n)) ∧
      (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 13 ∣ n ∧ 41 ∈ S ∧ 173 ∈ S)) →
    (¬ 17 ∣ n.factorization 65537 →
      7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
        (1 + r ^ n.factorization r).factorization 17) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 3 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 8 = 4 →
    17 ∈ S ∧ 542584411746660593 ∈ S ∧ 2 ∣ n.factorization 17 ∧ ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 17 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 17 ∣ 1 + r ^ n.factorization r) →
    16 ∣ n.factorization 17 →
    (n.factorization 17 % 32 = 16 → 257 ∈ S ∧ 1801601 ∈ S ∧ 52548582913 ∣ n ∧ 5 ≤ S.card) →
    (n.factorization 17 % 64 = 32 → 1409 ∈ S ∧ 165569 ∈ S ∧ 5 ≤ S.card) →
    (∀ t u, 4 ≤ t → Odd u → n.factorization 17 = 2 ^ t * u →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 17 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1) →
    (¬ 17 ∣ n.factorization 65537 →
      15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
        (1 + r ^ n.factorization r).factorization 17) →
    padicValNat 2 n ≤ A

-- Section 1. Lucas primality certificates.

lemma lprime_41761 : Nat.Prime 41761 := by
  apply lucas_primality 41761 (19 : ZMod 41761) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (41761 - 1 : ℕ) = 2 ^ 5 * 3 ^ 2 * 5 * 29 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 41760) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1a2)
        subst this
        exact lucas_ne_one (c := 3376) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 32388) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 6715) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_18913 : Nat.Prime 18913 := by
  apply lucas_primality 18913 (7 : ZMod 18913) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (18913 - 1 : ℕ) = 2 ^ 5 * 3 * 197 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 18912) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 6258) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 8505) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_184417 : Nat.Prime 184417 := by
  apply lucas_primality 184417 (10 : ZMod 184417) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (184417 - 1 : ℕ) = 2 ^ 5 * 3 * 17 * 113 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 184416) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 55043) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 166265) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 47985) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_1801601 : Nat.Prime 1801601 := by
  apply lucas_primality 1801601 (3 : ZMod 1801601) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (1801601 - 1 : ℕ) = 2 ^ 7 * 5 ^ 2 * 563 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 1801600) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1b)
      subst this
      exact lucas_ne_one (c := 539280) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 1131916) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_4887331 : Nat.Prime 4887331 := by
  apply lucas_primality 4887331 (2 : ZMod 4887331) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (4887331 - 1 : ℕ) = 2 * 3 * 5 * 7 * 17 * 37 ^ 2 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · rcases hq.dvd_mul.mp h1a1 with h1a1a | h1a1b
        · rcases hq.dvd_mul.mp h1a1a with h1a1a1 | h1a1a2
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1a1a1
            subst this
            exact lucas_ne_one (c := 4887330) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
          · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1a2
            subst this
            exact lucas_ne_one (c := 4764620) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a1b
          subst this
          exact lucas_ne_one (c := 2441749) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 2640579) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 1189475) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2)
    subst this
    exact lucas_ne_one (c := 3136202) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_52548582913 : Nat.Prime 52548582913 := by
  apply lucas_primality 52548582913 (11 : ZMod 52548582913) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (52548582913 - 1 : ℕ) = 2 ^ 9 * 3 * 7 * 4887331 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · rcases hq.dvd_mul.mp h1a with h1a1 | h1a2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a1)
        subst this
        exact lucas_ne_one (c := 52548582912) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1a2
        subst this
        exact lucas_ne_one (c := 46994880409) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 46703348919) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq lprime_4887331).mp h2
    subst this
    exact lucas_ne_one (c := 9230099656) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

lemma lprime_165569 : Nat.Prime 165569 := by
  apply lucas_primality 165569 (3 : ZMod 165569) (by reduce_mod_char)
  intro q hq hqd
  have hfac : (165569 - 1 : ℕ) = 2 ^ 6 * 13 * 199 := by norm_num
  rw [hfac] at hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with h1a | h1b
    · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1a)
      subst this
      exact lucas_ne_one (c := 165568) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1b
      subst this
      exact lucas_ne_one (c := 110200) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)
  · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2
    subst this
    exact lucas_ne_one (c := 23446) (by norm_num) (by norm_num) (by norm_num) (by reduce_mod_char)

-- Section 2. Helper lemmas for 17-adic forcing, LTE suppliers, excess, and companions.

lemma mem_S_from_17_pow {n p d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h17pf : 17 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (hd0 : 0 < d) (he_mod : n.factorization 17 % (2 * d) = d)
    (hpow : (17 : ZMod p) ^ d + 1 = 0) : p ∈ S := by
  have hdp : p ∣ 1 + 17 ^ n.factorization 17 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  have hdn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h17pf hdp)
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdn, h.2.ne'⟩
  have hpos := fact_pos hpf
  have hev := hEven p hpf hp3
  exact (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma dvd_n_from_17_pow {n p d : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h17pf : 17 ∈ n.primeFactors)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hd0 : 0 < d) (he_mod : n.factorization 17 % (2 * d) = d)
    (hpow : (17 : ZMod p) ^ d + 1 = 0) : p ∣ n := by
  have hdp : p ∣ 1 + 17 ^ n.factorization 17 := by
    rw [add_comm]
    exact dvd_pow_add_one_lift hd0 he_mod hpow
  exact dvd_of_dvd_two_mul (cop2 hp hp2) (dvd_two_mul_of_src h h17pf hdp)

lemma not_dvd_pow_add_one_of_pow_eq_one {b e p d k : ℕ}
    (hd : d ∣ e) (hodd : Odd k) (hpow : (b : ZMod p) ^ (d * k) = 1)
    (hp2 : p ≠ 2) (hp : p.Prime) :
    ¬ p ∣ b ^ e + 1 := by
  intro hdiv
  obtain ⟨m, rfl⟩ := hd
  have h0 : ((b ^ (d * m) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at h0
  have hneg : (b : ZMod p) ^ (d * m) = -1 := eq_neg_of_add_eq_zero_left h0
  have hlhs : ((b : ZMod p) ^ (d * m)) ^ k = 1 := by
    calc ((b : ZMod p) ^ (d * m)) ^ k = (b : ZMod p) ^ (d * m * k) := by rw [← pow_mul]
      _ = (b : ZMod p) ^ (d * k * m) := by ring_nf
      _ = ((b : ZMod p) ^ (d * k)) ^ m := by rw [pow_mul]
      _ = 1 ^ m := by rw [hpow]
      _ = 1 := one_pow m
  have hrhs : ((-1 : ZMod p)) ^ k = -1 := hodd.neg_one_pow
  have h1neg : (1 : ZMod p) = -1 := by
    calc (1 : ZMod p) = ((b : ZMod p) ^ (d * m)) ^ k := hlhs.symm
      _ = (-1 : ZMod p) ^ k := by rw [hneg]
      _ = -1 := hrhs
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + (1 : ZMod p)) h1neg
      _ = 0 := by ring
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))

lemma second_supplier_from_17 {n p : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hp65 : p ≠ 65537)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors)
    (h17pf : 17 ∈ n.primeFactors) (hppf : p ∈ n.primeFactors)
    (hp_ge2 : 2 ≤ n.factorization p)
    (hnot2 : ¬ p ∣ 2 ^ padicValNat 2 n + 1)
    (hnot65 : ¬ p ∣ 1 + 65537 ^ n.factorization 65537)
    (hd1 : p ∣ 17 ^ 2 + 1) (hnot2d : ¬ p ^ 2 ∣ 17 ^ 2 + 1)
    (he_mod : n.factorization 17 % 4 = 2)
    (hnd : ¬ p ∣ n.factorization 17) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ 17 ∧ r ≠ 65537 ∧ p ∣ 1 + r ^ n.factorization r := by
  let : Fact p.Prime := ⟨hp⟩
  set k := n.factorization 17 / 2
  have hodd_k : Odd k := ⟨n.factorization 17 / 4, by omega⟩
  have he_eq : n.factorization 17 = 2 * k := by dsimp only [k]; omega
  have hnot_pk : ¬ p ∣ k := fun hpk => hnd (he_eq ▸ dvd_mul_of_dvd_right hpk 2)
  have hnot_base : ¬ p ∣ 17 ^ 2 := fun hpb =>
    hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hpb))
  have hlte := padicValNat.pow_add_pow (x := 17 ^ 2) (y := 1)
    (hp.odd_of_ne_two hp2) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat p (17 ^ 2 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat p (17 ^ 2 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp (by simpa using hd1)
    have hlt2 : ¬ 2 ≤ padicValNat p (17 ^ 2 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hnot_pk
  have h17term : (1 + 17 ^ n.factorization 17).factorization p = 1 := by
    rw [Nat.factorization_def _ hp, add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact hnot2
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot65
  have hpterm : (1 + p ^ n.factorization p).factorization p = 0 :=
    factorization_one_add_pow_self_zero hp (fact_pos hppf)
  have hsum := factorization_two_mul_sum h hp hp2
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have h17_in2 : 17 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h17pf⟩⟩
  have hp_in3 : p ∈ ((n.primeFactors.erase 2).erase 65537).erase 17 :=
    Finset.mem_erase.mpr ⟨hp17, Finset.mem_erase.mpr ⟨hp65, Finset.mem_erase.mpr ⟨hp2, hppf⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h17_in2, ← Finset.add_sum_erase _ _ hp_in3] at hsum
  rw [h2term, h65term, h17term, hpterm, zero_add, zero_add, zero_add] at hsum
  set rem := (((n.primeFactors.erase 2).erase 65537).erase 17).erase p
  have hrem_ne : ∑ r ∈ rem, (1 + r ^ n.factorization r).factorization p ≠ 0 := by omega
  obtain ⟨r, hr, hrpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrem_ne
  have hr_p : r ≠ p := Finset.ne_of_mem_erase hr
  have hr3 := Finset.mem_of_mem_erase hr
  have hr_17 : r ≠ 17 := Finset.ne_of_mem_erase hr3
  have hr2 := Finset.mem_of_mem_erase hr3
  have hr_65 : r ≠ 65537 := Finset.ne_of_mem_erase hr2
  have hr1 := Finset.mem_of_mem_erase hr2
  have hr_2 : r ≠ 2 := Finset.ne_of_mem_erase hr1
  have hrpf : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr1
  exact ⟨r, hrpf, hr_2, hr_p, hr_17, hr_65, Nat.dvd_of_factorization_pos hrpos⟩

lemma seventeen_excess {n m : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (h2pf : 2 ∈ n.primeFactors) (h65pf : 65537 ∈ n.primeFactors) (h17pf : 17 ∈ n.primeFactors)
    (h17not2 : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1)
    (he65_mod : n.factorization 65537 % 8 = 4)
    (hm : m + 1 ≤ n.factorization 17)
    (hnd17 : ¬ 17 ∣ n.factorization 65537) :
    m ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
      (1 + r ^ n.factorization r).factorization 17 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  set k := n.factorization 65537 / 4
  have hodd_k : Odd k := ⟨n.factorization 65537 / 8, by omega⟩
  have he_eq : n.factorization 65537 = 4 * k := by dsimp only [k]; omega
  have hnot_17k : ¬ 17 ∣ k := fun hpk => hnd17 (he_eq ▸ dvd_mul_of_dvd_right hpk 4)
  have hd1 : 17 ∣ 65537 ^ 4 + 1 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
  have hnot2d : ¬ 17 ^ 2 ∣ 65537 ^ 4 + 1 :=
    not_sq_dvd_pow_add_one_of_zmod (q := 289) (c := 153) (by norm_num) (by norm_num) (by norm_num)
      (by reduce_mod_char)
  have hnot_base : ¬ 17 ∣ 65537 ^ 4 := fun hpb => by
    have h17eq := (Nat.prime_dvd_prime_iff_eq (by norm_num) fermat_four_prime).mp
      ((by norm_num : Nat.Prime 17).dvd_of_dvd_pow hpb)
    omega
  have hlte := padicValNat.pow_add_pow (x := 65537 ^ 4) (y := 1)
    (by norm_num) hd1 hnot_base hodd_k
  rw [one_pow, ← pow_mul, ← he_eq] at hlte
  have hv_base : padicValNat 17 (65537 ^ 4 + 1) = 1 := by
    have hge1 : 1 ≤ padicValNat 17 (65537 ^ 4 + 1) :=
      (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp ((pow_one 17).symm ▸ hd1)
    have hlt2 : ¬ 2 ≤ padicValNat 17 (65537 ^ 4 + 1) := fun h2' =>
      hnot2d ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr h2')
    omega
  have hv_k : padicValNat 17 k = 0 := padicValNat.eq_zero_of_not_dvd hnot_17k
  have h65term : (1 + 65537 ^ n.factorization 65537).factorization 17 = 1 := by
    rw [Nat.factorization_def _ (by norm_num), add_comm, hlte, hv_base, hv_k, add_zero]
  have h2term : (1 + 2 ^ n.factorization 2).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    exact h17not2
  have h17term : (1 + 17 ^ n.factorization 17).factorization 17 = 0 :=
    factorization_one_add_pow_self_zero (by norm_num) (fact_pos h17pf)
  have hsum := factorization_two_mul_sum (p := 17) h (by norm_num) (by norm_num)
  have h65_in1 : 65537 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h65pf⟩
  have h17_in2 : 17 ∈ (n.primeFactors.erase 2).erase 65537 :=
    Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h17pf⟩⟩
  rw [← Finset.add_sum_erase _ _ h2pf, ← Finset.add_sum_erase _ _ h65_in1,
    ← Finset.add_sum_erase _ _ h17_in2] at hsum
  rw [h2term, h65term, h17term, zero_add, zero_add] at hsum
  omega

lemma companion_17_pow_two {n t u : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h17pf : 17 ∈ n.primeFactors)
    (_ht : 4 ≤ t) (hu : Odd u) (he : n.factorization 17 = 2 ^ t * u) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 17 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 := by
  have hmod4 : (17 ^ (2 ^ t) + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  set M := (17 ^ (2 ^ t) + 1) / 2
  have h2M : 2 * M = 17 ^ (2 ^ t) + 1 := by omega
  have hModd : M % 2 = 1 := by omega
  have hMgt1 : 1 < M := by
    have h1 : 17 ^ 1 ≤ 17 ^ (2 ^ t) :=
      Nat.pow_le_pow_right (by norm_num) (pow_pos (by norm_num : 0 < 2) t)
    omega
  set r := M.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrM : r ∣ M := Nat.minFac_dvd M
  have hr2 : r ≠ 2 := fun h2r => by
    have : 2 ∣ M := h2r ▸ hrM
    omega
  have hrd : r ∣ 17 ^ (2 ^ t) + 1 := hrM.trans ⟨2, by rw [mul_comm, h2M]⟩
  have hr17 : r ≠ 17 := fun h17r => by
    have hpow : 17 ∣ 17 ^ (2 ^ t) := dvd_pow_self 17 (pow_ne_zero t (by norm_num))
    exact (by norm_num : Nat.Prime 17).not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr (h17r ▸ hrd))
  have hlift : 17 ^ (2 ^ t) + 1 ∣ 1 + 17 ^ n.factorization 17 := by
    have hl := hu.nat_add_dvd_pow_add_pow (17 ^ (2 ^ t)) 1
    rw [one_pow, ← pow_mul, ← he, add_comm (17 ^ n.factorization 17) 1] at hl
    exact hl
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hrp hr2) (dvd_two_mul_of_src h h17pf (hrd.trans hlift))
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, h.2.ne'⟩
  let : Fact r.Prime := ⟨hrp⟩
  have hz0 : ((17 ^ (2 ^ t) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
  push_cast at hz0
  have hneg : (17 : ZMod r) ^ (2 ^ t) = -1 := eq_neg_of_add_eq_zero_left hz0
  have hF : (17 : ZMod r) ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg, neg_one_sq]
  have hB : (17 : ZMod r) ^ (2 ^ t) ≠ 1 := by
    rw [hneg]
    intro hbad
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      calc ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 := by norm_num
        _ = (1 : ZMod r) + (-1 : ZMod r) := congrArg ((1 : ZMod r) + ·) hbad.symm
        _ = 0 := by ring
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h2z))
  have hnz : (17 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ (by norm_num))] at hF
    exact zero_ne_one hF
  have ho : orderOf (17 : ZMod r) = 2 ^ (t + 1) := orderOf_eq_prime_pow hB hF
  have hord : 2 ^ (t + 1) ∣ r - 1 := by
    simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz
  exact ⟨r, hrpf, hr2, hr17, hrd, hord⟩

lemma fact_eq_one_of_not_mem_S {n p : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hppf : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hppf
  have hpos := fact_pos hppf
  have hnot2 : ¬ 2 ≤ n.factorization p := fun he =>
    hpS ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
  omega

lemma dvd_n_of_simple_dvd {n p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + p) : q ∣ n := by
  have hd : q ∣ 1 + p ^ n.factorization p := by simpa [hp1] using hdvd
  exact dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h hppf hd)

lemma mem_S_of_simple_dvd_mod3 {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) (hdvd : q ∣ 1 + p) : q ∈ S := by
  have hdn : q ∣ n := dvd_n_of_simple_dvd h hppf hp1 hq hq2 hdvd
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdn, h.2.ne'⟩
  have hpos := fact_pos hqpf
  have hev := hEven q hqpf hq3
  exact (hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma mem_S_of_simple_sq_dvd {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ^ 2 ∣ 1 + p) : q ∈ S := by
  have hd : q ^ 2 ∣ 1 + p ^ n.factorization p := by simpa [hp1] using hdvd
  have hsq : q ^ 2 ∣ n := dvd_of_dvd_two_mul ((cop2 hq hq2).pow_left 2) (dvd_two_mul_of_src h hppf hd)
  exact (hS q).mpr ⟨hq, hq2, hsq⟩

lemma card_ge_four_of_mem {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  simpa [hcard] using Finset.card_le_card hsub

lemma card_ge_five_of_mem {S : Finset ℕ} {a b c d e : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  simpa [hcard] using Finset.card_le_card hsub

-- Section 3. Main theorem combining all four 2-adic branches of n.factorization 17.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h S hS hCard hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65 h17 h17sup => ?_⟩
  rcases h17 with ⟨h17S, hp4S, h17even, h17not2⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega), hn0⟩
  have h65pf : 65537 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 65537).mp hFer
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 65537 (by norm_num)).trans hsq, hn0⟩
  have h17pf : 17 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 17).mp h17S
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 17 (by norm_num)).trans hsq, hn0⟩
  have he_pos : 1 ≤ n.factorization 17 := fact_pos h17pf
  have ha4 : 4 ∣ padicValNat 2 n := by omega
  have he65_4 : 4 ∣ n.factorization 65537 := by omega
  have h4cases : n.factorization 17 % 4 = 2 ∨ n.factorization 17 % 8 = 4 ∨
      n.factorization 17 % 16 = 8 ∨ 16 ∣ n.factorization 17 := by omega
  rcases h4cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: e17 % 4 = 2
    have h5S : 5 ∈ S := mem_S_from_17_pow (d := 2) h hS hEven h17pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc1 (by reduce_mod_char)
    have h29S : 29 ∈ S := mem_S_from_17_pow (d := 2) h hS hEven h17pf (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hc1 (by reduce_mod_char)
    have hcard5 : 5 ≤ S.card :=
      card_ge_five_of_mem h5S h17S h29S hFer hp4S
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have h5pf : 5 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 5).mp h5S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 5 (by norm_num)).trans hsq, hn0⟩
    have h29pf : 29 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 29).mp h29S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 29 (by norm_num)).trans hsq, hn0⟩
    have h5even : 2 ∣ n.factorization 5 := Nat.dvd_of_mod_eq_zero (hEven 5 h5pf (by norm_num))
    have h29even : 2 ∣ n.factorization 29 := Nat.dvd_of_mod_eq_zero (hEven 29 h29pf (by norm_num))
    have h5not2 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_pow_add_one_of_pow_eq_one (k := 1) ha4 ⟨0, rfl⟩ (by reduce_mod_char) (by norm_num) (by norm_num)
    have h5not65 : ¬ 5 ∣ 1 + 65537 ^ n.factorization 65537 := by
      rw [add_comm]
      exact not_dvd_pow_add_one_of_pow_eq_one (k := 1) he65_4 ⟨0, rfl⟩ (by reduce_mod_char)
        (by norm_num) (by norm_num)
    have h29not2 : ¬ 29 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_pow_add_one_of_pow_eq_one (k := 7) ha4 ⟨3, rfl⟩ (by reduce_mod_char) (by norm_num) (by norm_num)
    have h29not65 : ¬ 29 ∣ 1 + 65537 ^ n.factorization 65537 := by
      rw [add_comm]
      exact not_dvd_pow_add_one_of_pow_eq_one (k := 7) he65_4 ⟨3, rfl⟩ (by reduce_mod_char)
        (by norm_num) (by norm_num)
    have h5sup : ¬ 5 ∣ n.factorization 17 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 5 ∣ 1 + r ^ n.factorization r :=
      second_supplier_from_17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h2pf h65pf h17pf h5pf
        ((Nat.prime_five.pow_dvd_iff_le_factorization hn0).mp ((hS 5).mp h5S).2.2)
        h5not2 h5not65 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 25) (c := 15) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc1
    have h29sup : ¬ 29 ∣ n.factorization 17 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 29 ∧ r ≠ 17 ∧ r ≠ 65537 ∧ 29 ∣ 1 + r ^ n.factorization r :=
      second_supplier_from_17 h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        h2pf h65pf h17pf h29pf
        (((by norm_num : Nat.Prime 29).pow_dvd_iff_le_factorization hn0).mp ((hS 29).mp h29S).2.2)
        h29not2 h29not65 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 841) (c := 290) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc1
    exact (h1 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc1
      ⟨h5S, h29S, h5even, h29even, h5not2, h5not65, h29not2, h29not65⟩ h5sup h29sup).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · -- Branch H2: e17 % 8 = 4
    have h41n : 41761 ∣ n := dvd_n_from_17_pow (d := 4) h h17pf lprime_41761 (by norm_num) (by norm_num) hc2
      (by reduce_mod_char)
    have h41pf : 41761 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_41761, h41n, hn0⟩
    have hex : ¬ 17 ∣ n.factorization 65537 →
        3 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
          (1 + r ^ n.factorization r).factorization 17 := fun hnd =>
      seventeen_excess h h2pf h65pf h17pf h17not2 he65 (by omega) hnd
    by_cases h41S : 41761 ∈ S
    · have hcard4 : 4 ≤ S.card :=
        card_ge_four_of_mem h17S h41S hFer hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact (h2 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc2 ⟨h41n, Or.inl h41S⟩ hex).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · have h41_1 : n.factorization 41761 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h41pf (by norm_num) h41S
      have h7n : 7 ∣ n := dvd_n_of_simple_dvd h h41pf h41_1 (by norm_num) (by norm_num) (by norm_num)
      have h19n : 19 ∣ n := dvd_n_of_simple_dvd h h41pf h41_1 (by norm_num) (by norm_num) (by norm_num)
      have h157n : 157 ∣ n := dvd_n_of_simple_dvd h h41pf h41_1 (by norm_num) (by norm_num) (by norm_num)
      have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19n, hn0⟩
      by_cases h19S : 19 ∈ S
      · have hcard4 : 4 ≤ S.card :=
          card_ge_four_of_mem h17S h19S hFer hp4S
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact (h2 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
          ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc2
          ⟨h41n, Or.inr ⟨h41_1, h7n, h19n, h157n, Or.inl h19S⟩⟩ hex).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · have h19_1 : n.factorization 19 = 1 :=
          fact_eq_one_of_not_mem_S hn0 hS h19pf (by norm_num) h19S
        have h5S : 5 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h19pf h19_1
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hcard4 : 4 ≤ S.card :=
          card_ge_four_of_mem h5S h17S hFer hp4S
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        exact (h2 n h S hS hcard4 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
          ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc2
          ⟨h41n, Or.inr ⟨h41_1, h7n, h19n, h157n, Or.inr h5S⟩⟩ hex).trans
          ((le_max_right _ _).trans (le_max_left _ _))
  · -- Branch H3: e17 % 16 = 8
    have h189n : 18913 ∣ n := dvd_n_from_17_pow (d := 8) h h17pf lprime_18913 (by norm_num) (by norm_num) hc3
      (by reduce_mod_char)
    have h184n : 184417 ∣ n := dvd_n_from_17_pow (d := 8) h h17pf lprime_184417 (by norm_num) (by norm_num) hc3
      (by reduce_mod_char)
    have h189pf : 18913 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_18913, h189n, hn0⟩
    have h184pf : 184417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_184417, h184n, hn0⟩
    have hex : ¬ 17 ∣ n.factorization 65537 →
        7 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
          (1 + r ^ n.factorization r).factorization 17 := fun hnd =>
      seventeen_excess h h2pf h65pf h17pf h17not2 he65 (by omega) hnd
    by_cases h189S : 18913 ∈ S <;> by_cases h184S : 184417 ∈ S
    · have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h17S h189S hFer h184S hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc3
        ⟨h189n, h184n, Or.inl h189S, Or.inl h184S⟩ hex).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h184_1 : n.factorization 184417 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h184pf (by norm_num) h184S
      have h13n : 13 ∣ n := dvd_n_of_simple_dvd h h184pf h184_1 (by norm_num) (by norm_num) (by norm_num)
      have h41S : 41 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h184pf h184_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h173S : 173 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h184pf h184_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h17S h41S h189S hFer hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc3
        ⟨h189n, h184n, Or.inl h189S, Or.inr ⟨h184_1, h13n, h41S, h173S⟩⟩ hex).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h189_1 : n.factorization 18913 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h189pf (by norm_num) h189S
      have h7S : 7 ∈ S := mem_S_of_simple_sq_dvd h hS h189pf h189_1 (by norm_num) (by norm_num) (by norm_num)
      have h193n : 193 ∣ n := dvd_n_of_simple_dvd h h189pf h189_1 (by norm_num) (by norm_num) (by norm_num)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h7S h17S hFer h184S hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc3
        ⟨h189n, h184n, Or.inr ⟨h189_1, h7S, h193n⟩, Or.inl h184S⟩ hex).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have h189_1 : n.factorization 18913 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h189pf (by norm_num) h189S
      have h7S : 7 ∈ S := mem_S_of_simple_sq_dvd h hS h189pf h189_1 (by norm_num) (by norm_num) (by norm_num)
      have h193n : 193 ∣ n := dvd_n_of_simple_dvd h h189pf h189_1 (by norm_num) (by norm_num) (by norm_num)
      have h184_1 : n.factorization 184417 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h184pf (by norm_num) h184S
      have h13n : 13 ∣ n := dvd_n_of_simple_dvd h h184pf h184_1 (by norm_num) (by norm_num) (by norm_num)
      have h41S : 41 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h184pf h184_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h173S : 173 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h184pf h184_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h7S h17S h41S hFer hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
        ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc3
        ⟨h189n, h184n, Or.inr ⟨h189_1, h7S, h193n⟩, Or.inr ⟨h184_1, h13n, h41S, h173S⟩⟩ hex).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · -- Branch H4: 16 | e17
    have he16 : 16 ≤ n.factorization 17 := Nat.le_of_dvd he_pos hc4
    have hmod16 : n.factorization 17 % 32 = 16 →
        257 ∈ S ∧ 1801601 ∈ S ∧ 52548582913 ∣ n ∧ 5 ≤ S.card := fun hm16 => by
      have h257S : 257 ∈ S := mem_S_from_17_pow (d := 16) h hS hEven h17pf (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hm16 (by reduce_mod_char)
      have h180S : 1801601 ∈ S := mem_S_from_17_pow (d := 16) h hS hEven h17pf lprime_1801601
        (by norm_num) (by norm_num) (by norm_num) hm16 (by reduce_mod_char)
      have h525n : 52548582913 ∣ n := dvd_n_from_17_pow (d := 16) h h17pf lprime_52548582913
        (by norm_num) (by norm_num) hm16 (by reduce_mod_char)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h17S h257S hFer h180S hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact ⟨h257S, h180S, h525n, hcard5⟩
    have hmod32 : n.factorization 17 % 64 = 32 →
        1409 ∈ S ∧ 165569 ∈ S ∧ 5 ≤ S.card := fun hm32 => by
      have h1409S : 1409 ∈ S := mem_S_from_17_pow (d := 32) h hS hEven h17pf lprime_1409
        (by norm_num) (by norm_num) (by norm_num) hm32 (by reduce_mod_char)
      have h165S : 165569 ∈ S := mem_S_from_17_pow (d := 32) h hS hEven h17pf lprime_165569
        (by norm_num) (by norm_num) (by norm_num) hm32 (by reduce_mod_char)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h17S h1409S hFer h165S hp4S
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact ⟨h1409S, h165S, hcard5⟩
    have hcomp : ∀ t u, 4 ≤ t → Odd u → n.factorization 17 = 2 ^ t * u →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 17 ∧ r ∣ 17 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 :=
      fun t u ht hu he => companion_17_pow_two h h17pf ht hu he
    have hex : ¬ 17 ∣ n.factorization 65537 →
        15 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 65537).erase 17,
          (1 + r ^ n.factorization r).factorization 17 := fun hnd =>
      seventeen_excess h h2pf h65pf h17pf h17not2 he65 (by omega) hnd
    exact (h4 n h S hS hCard hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he65
      ⟨h17S, hp4S, h17even, h17not2⟩ h17sup hc4 hmod16 hmod32 hcomp hex).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H2_R1
