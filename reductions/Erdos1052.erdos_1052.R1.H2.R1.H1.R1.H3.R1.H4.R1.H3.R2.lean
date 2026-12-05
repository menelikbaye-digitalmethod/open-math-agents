import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.
-- Credit: @Rickxscz (incorporating and extending observations by @manolosake and @MechaNuggan).
-- uses note #189905
-- uses note #199111
--
-- Splits step H3 of R1.H2.R1.H1.R1.H3.R1.H4.R1 (3 not dividing n, 8 | a, a >= 125, at least two
-- repeated odd primes) into three disjoint sub-families (H1, H2, H3) with sharper lower bounds on
-- a = padicValNat 2 n, stronger multiplicative-order and odd-valuation second-source constraints,
-- higher Fermat-stratum forced repeated primes, and repeated-prime component propagation.
--
-- PROVED BELOW (no hypothesis needed):
--  1. Order & quadratic-character congruence (two_pow_add_two_dvd_pred): for every t >= 2 with
--     2^t | a and every prime q | 2^a + 1, 2^(t+2) | q - 1.  In particular, for 8 | a every prime
--     divisor of 2^a + 1 is 1 mod 32, and any 2 mod 3 prime divisor satisfies q % 96 = 65 and
--     257 <= q.
--  2. Odd-valuation second source (exists_odd_val_second_source): since 2^a + 1 = 2 mod 3, some
--     z in S has z % 96 = 65, 257 <= z, odd v_z(2^a + 1), and a distinct odd prime q | n with
--     odd v_z(1 + q^e(q)) (even when z^2 | 2^a + 1).
--  3. Higher Fermat strata (fermat_32_64): a % 64 = 32 forces 641 in S and 6700417 | n;
--     a % 128 = 64 forces 274177 | n and 67280421310721 in S.
--  4. Component propagation (component_propagation): forced repeated primes from 257 in S,
--     65537 in S, and 641 in S in low dyadic exponent classes, plus 4 | e(q) for all repeated
--     q = 2 mod 3 with q % 5 in {2, 3} when not 5 | n.
--  5. Exact-prime weight bounds with parity |T| <= a, sharper 1/(6*(Y-6)) and 1/(30*(Y-30))
--     telescoping, and Bernoulli tail:
--       * H1 (5 in S and 7 simple): 136 <= a (152 <= a if not 11 | n), and
--         5^2 | prod_(q != 2, 5) (1 + q^e(q));
--       * H2 (not 5 | n): every simple odd prime has p % 5 != 4, pushing the bound to 608 <= a;
--       * H3 (5 in S and 7 not simple): 488 <= a, and 5^2 | prod_(q != 2, 5) (1 + q^e(q)).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1 (card_odd_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self
  two_dvd_of_isUnitaryPerfect zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq factor_le_one factor_le_two
  one_le_prod_rat prod_le_of_subset_rat one_le_list take_mono list_bound)

-- H1: 3 not dividing n, 8 | a, 5 in S, 7 simple (n.factorization 7 = 1), 136 <= a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 136 ≤ padicValNat 2 n →
    (¬ 11 ∣ n → 152 ≤ padicValNat 2 n) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 = 1 →
    5 ^ 2 ∣ ∏ q ∈ (n.primeFactors.erase 2).erase 5, (1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

-- H2: 3 not dividing n, 8 | a, 5 not dividing n, 608 <= a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → padicValNat 2 n % 8 = 0 → 608 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      n.factorization 257 % 4 = 0 ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      n.factorization 65537 % 4 = 0 ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    padicValNat 2 n ≤ A

-- H3: 3 not dividing n, 8 | a, 5 in S, 7 not simple (n.factorization 7 != 1), 488 <= a.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 8 = 0 → 488 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → n.factorization 7 ≠ 1 →
    5 ^ 2 ∣ ∏ q ∈ (n.primeFactors.erase 2).erase 5, (1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

-- Section 1. Primality certificates and modular divisibility helpers.

theorem prime_274177 : Nat.Prime 274177 := by
  refine lucas_primality 274177 (5 : ZMod 274177) ?_ (fun q hq hd => ?_)
  · rw [show 274177 - 1 = 274176 from by norm_num]
    reduce_mod_char
  · have e : 274177 - 1 = [2 ^ 8, 3 ^ 2, 7 ^ 1, 17 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 2 = 137088 from by norm_num]
      have h2 : (5 : ZMod 274177) ^ 137088 = ((274176 : ℕ) : ZMod 274177) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 3 = 91392 from by norm_num]
      have h2 : (5 : ZMod 274177) ^ 91392 = ((135453 : ℕ) : ZMod 274177) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 7 = 39168 from by norm_num]
      have h2 : (5 : ZMod 274177) ^ 39168 = ((2009 : ℕ) : ZMod 274177) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (274177 - 1) / 17 = 16128 from by norm_num]
      have h2 : (5 : ZMod 274177) ^ 16128 = ((216812 : ℕ) : ZMod 274177) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime_311537 : Nat.Prime 311537 := by
  refine lucas_primality 311537 (3 : ZMod 311537) ?_ (fun q hq hd => ?_)
  · rw [show 311537 - 1 = 311536 from by norm_num]
    reduce_mod_char
  · have e : 311537 - 1 = [2 ^ 4, 19471 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (311537 - 1) / 2 = 155768 from by norm_num]
      have h2 : (3 : ZMod 311537) ^ 155768 = ((311536 : ℕ) : ZMod 311537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (311537 - 1) / 19471 = 16 from by norm_num]
      have h2 : (3 : ZMod 311537) ^ 16 = ((54615 : ℕ) : ZMod 311537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime_1034849 : Nat.Prime 1034849 := by
  refine lucas_primality 1034849 (3 : ZMod 1034849) ?_ (fun q hq hd => ?_)
  · rw [show 1034849 - 1 = 1034848 from by norm_num]
    reduce_mod_char
  · have e : 1034849 - 1 = [2 ^ 5, 73 ^ 1, 443 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1034849 - 1) / 2 = 517424 from by norm_num]
      have h2 : (3 : ZMod 1034849) ^ 517424 = ((1034848 : ℕ) : ZMod 1034849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1034849 - 1) / 73 = 14176 from by norm_num]
      have h2 : (3 : ZMod 1034849) ^ 14176 = ((843721 : ℕ) : ZMod 1034849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1034849 - 1) / 443 = 2336 from by norm_num]
      have h2 : (3 : ZMod 1034849) ^ 2336 = ((253224 : ℕ) : ZMod 1034849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · rw [show 2998279 - 1 = 2998278 from by norm_num]
    reduce_mod_char
  · have e : 2998279 - 1 = [2 ^ 1, 3 ^ 2, 166571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 2 = 1499139 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 1499139 = ((2998278 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 3 = 999426 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 999426 = ((2714024 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 166571 = 18 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 18 = ((642498 : ℕ) : ZMod 2998279) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime_6700417 : Nat.Prime 6700417 := by
  refine lucas_primality 6700417 (5 : ZMod 6700417) ?_ (fun q hq hd => ?_)
  · rw [show 6700417 - 1 = 6700416 from by norm_num]
    reduce_mod_char
  · have e : 6700417 - 1 = [2 ^ 7, 3 ^ 1, 17449 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 2 = 3350208 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 3350208 = ((6700416 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 3 = 2233472 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 2233472 = ((660974 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6700417 - 1) / 17449 = 384 from by norm_num]
      have h2 : (5 : ZMod 6700417) ^ 384 = ((1909498 : ℕ) : ZMod 6700417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 = ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 = ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 = ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 = ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2998279).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 = ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem odd_mul_pow_add_one {b d e : ℕ} (he : e % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ e + 1 := by
  have hd : e = d * (2 * (e / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * d)
    rw [he] at hdiv
    linarith
  rw [hd, pow_mul]
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 ⟨e / (2 * d), rfl⟩
  rwa [one_pow] at h

theorem dvd_n_of_dvd_two_pow_add_one {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf, fact2_eq n, add_comm 1] at E
  have hd2n : q ∣ 2 * n := E ▸ hd.mul_right _
  rcases hq.dvd_mul.mp hd2n with hq_2 | hqn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2) hq2
  · exact hqn

theorem dvd_n_of_dvd_component {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ hp] at E
  have hd2n : q ∣ 2 * n := E ▸ hd.mul_right _
  rcases hq.dvd_mul.mp hd2n with hq_2 | hqn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2) hq2
  · exact hqn

theorem mem_S_of_mod3_eq_two {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hqp : q.Prime) (hq_ne2 : q ≠ 2) (hq3 : q % 3 = 2) (hqn : q ∣ n) : q ∈ S := by
  have hn : n ≠ 0 := h.2.ne'
  have hpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn⟩
  have he1 : 1 ≤ n.factorization q := fact_pos hpf
  have hev : n.factorization q % 2 = 0 := hq2 q hpf hq3
  have he2 : 2 ≤ n.factorization q := by omega
  have hsq : q ^ 2 ∣ n :=
    (pow_dvd_pow q he2).trans (Nat.ordProj_dvd n q)
  exact (hS q).mpr ⟨hqp, hq_ne2, hsq⟩

-- Section 2. Multiplicative order, quadratic character of 2, and odd-valuation second source.

theorem neg_one_ne_one_zmod {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro heq
  have h2z : ((2 : ℕ) : ZMod q) = 0 := by
    have : (2 : ZMod q) = 0 := by linear_combination -heq
    exact_mod_cast this
  have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 q).mp h2z)
  omega

theorem two_pow_add_two_dvd_pred {t a q : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hda : 2 ^ t ∣ a)
    (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) : 2 ^ (t + 2) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  have hqgt2 : 2 < q := by
    have := hq.two_le
    omega
  have hf : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, rfl⟩ := hda
  have hneg : (2 : ZMod q) ^ (2 ^ t * m) = -1 := by
    have h0 : ((2 ^ (2 ^ t * m) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hx : ((2 : ZMod q) ^ m) ^ (2 ^ t) = -1 := by
    rw [← pow_mul, mul_comm]
    exact hneg
  have hord1 : orderOf ((2 : ZMod q) ^ m) = 2 ^ (t + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := t)
      (by rw [hx]; exact neg_one_ne_one_zmod hqgt2)
      (by rw [pow_succ, pow_mul, hx]; norm_num)
  have hx0 : (2 : ZMod q) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hd1 : 2 ^ (t + 1) ∣ q - 1 := hord1 ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have h8 : 8 ∣ q - 1 := (pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)).trans hd1
  have hq8 : q % 8 = 1 := by
    obtain ⟨k, hk⟩ := h8
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hr2 : r ^ 2 = (2 : ZMod q) := by
    rw [sq]
    exact hr.symm
  have hy : (r ^ m) ^ (2 ^ (t + 1)) = -1 := by
    calc (r ^ m) ^ (2 ^ (t + 1))
        = r ^ (m * (2 * 2 ^ t)) := by rw [← pow_mul, pow_succ, mul_comm (2 ^ t) 2]
      _ = (r ^ 2) ^ (m * 2 ^ t) := by rw [← pow_mul]; congr 1; ring
      _ = ((2 : ZMod q) ^ m) ^ (2 ^ t) := by rw [hr2, ← pow_mul]
      _ = -1 := hx
  have hord2 : orderOf (r ^ m) = 2 ^ (t + 2) :=
    orderOf_eq_prime_pow (p := 2) (n := t + 1)
      (by rw [hy]; exact neg_one_ne_one_zmod hqgt2)
      (by rw [pow_succ, pow_mul, hy]; norm_num)
  have hy0 : r ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hy
    exact one_ne_zero (neg_eq_zero.mp hy.symm)
  exact hord2 ▸ ZMod.orderOf_dvd_card_sub_one hy0

theorem odd_factor_two_mod_three {M : ℕ} (hM : M % 3 = 2) :
    ∃ z ∈ M.primeFactors, z % 3 = 2 ∧ Odd (M.factorization z) := by
  have hM0 : M ≠ 0 := by omega
  by_contra hnone
  push Not at hnone
  have hmod1 : (∏ p ∈ M.primeFactors, p ^ M.factorization p) % 3 = 1 := by
    have key : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ M.factorization p % 3 = 1) →
        (∏ p ∈ s, p ^ M.factorization p) % 3 = 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Nat.mul_mod, hs a (Finset.mem_insert_self a s),
          ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
    apply key
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have : 3 ∣ M := h3p.trans hpd
      omega
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
    · rw [Nat.pow_mod, h1, one_pow]; rfl
    · have hev : Even (M.factorization p) := Nat.not_odd_iff_even.mp (hnone p hp h2)
      obtain ⟨k, hk⟩ := hev
      rw [hk, show k + k = 2 * k by ring, pow_mul, Nat.pow_mod, Nat.pow_mod p 2 3, h2]
      norm_num
  rw [prod_primeFactors_pow_self hM0] at hmod1
  omega

theorem exists_odd_val_second_source {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (ha8 : padicValNat 2 n % 8 = 0) (ha1 : 1 ≤ padicValNat 2 n) :
    ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z) := by
  have hn : n ≠ 0 := h.2.ne'
  set a := padicValNat 2 n
  have ha_mod3 : (2 ^ a + 1) % 3 = 2 := by
    have hev : a = 2 * (a / 2) := by omega
    rw [hev, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨z, hzpf, hz3, hodd_a⟩ := odd_factor_two_mod_three ha_mod3
  have hzp : z.Prime := Nat.prime_of_mem_primeFactors hzpf
  have hzd : z ∣ 2 ^ a + 1 := Nat.dvd_of_mem_primeFactors hzpf
  have hz2 : z ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hzd
    omega
  have h32 : 32 ∣ z - 1 := by
    have := two_pow_add_two_dvd_pred (t := 3) (a := a) (q := z) (by norm_num) ha1
      (Nat.dvd_of_mod_eq_zero ha8) hzp hzd
    simpa using this
  have hz96 : z % 96 = 65 := by
    obtain ⟨k, hk⟩ := h32
    have := hzp.two_le
    omega
  have hz257 : 257 ≤ z := by
    by_contra hlt
    have hcases : z = 65 ∨ z = 161 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hzp
  have hzn : z ∣ n := dvd_n_of_dvd_two_pow_add_one h hzp hz2 hzd
  have hzS : z ∈ S := mem_S_of_mod3_eq_two h hS hq2 hzp hz2 hz3 hzn
  have hznpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hzp, hzn, hn⟩
  have hzev : Even (n.factorization z) := Nat.even_iff.mpr (hq2 z hznpf hz3)
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf, fact2_eq n, add_comm 1 (2 ^ a)] at E
  have hne_lhs1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hne_lhs2 : ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hfv : ((2 ^ a + 1) * ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization z =
      (2 * n).factorization z := congrArg (fun x => x.factorization z) E
  rw [Nat.factorization_mul hne_lhs1 hne_lhs2, Finsupp.add_apply,
    Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn, Finsupp.add_apply] at hfv
  have hf2z : (2 : ℕ).factorization z = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h2 => hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp h2))
  rw [hf2z, zero_add] at hfv
  have hsum_odd : Odd (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization z) := by
    obtain ⟨k1, hk1⟩ := hodd_a
    obtain ⟨k2, hk2⟩ := hzev
    rw [Nat.odd_iff]
    omega
  have hex : ∃ q ∈ n.primeFactors.erase 2, Odd ((1 + q ^ n.factorization q).factorization z) := by
    by_contra hall
    push Not at hall
    have heven_sum : Even (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization z) := by
      have key : ∀ s : Finset ℕ, (∀ q ∈ s, Even ((1 + q ^ n.factorization q).factorization z)) →
          Even (∑ q ∈ s, (1 + q ^ n.factorization q).factorization z) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert x s hx ih =>
          intro hs
          rw [Finset.sum_insert hx]
          exact (hs x (Finset.mem_insert_self x s)).add (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
      exact key _ (fun q hq => Nat.not_odd_iff_even.mp (hall q hq))
    exact (Nat.not_even_iff_odd.mpr hsum_odd) heven_sum
  obtain ⟨q, hqer, hqodd⟩ := hex
  have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqer
  have hqne2 : q ≠ 2 := Finset.ne_of_mem_erase hqer
  have hqnez : q ≠ z := by
    rintro rfl
    have hzdq : q ∣ 1 + q ^ n.factorization q := by
      have hpos : (1 + q ^ n.factorization q).factorization q ≠ 0 := by
        obtain ⟨k, hk⟩ := hqodd
        omega
      exact Nat.dvd_of_factorization_pos hpos
    have hze := fact_pos hqpf
    have : q ∣ 1 := (Nat.dvd_add_left (dvd_pow_self q (by omega))).mp hzdq
    exact hzp.one_lt.ne' (Nat.dvd_one.mp this)
  exact ⟨z, hzS, hz3, hz257, hz96, hodd_a, q, hqpf, hqne2, hqnez, hqodd⟩

-- Section 3. Higher Fermat strata and component propagation.

theorem fermat_32_64 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) :
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) ∧
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) := by
  constructor
  · intro h64
    have hmul := odd_mul_pow_add_one (b := 2) (d := 32) (e := padicValNat 2 n) h64
    have h641d : 641 ∣ 2 ^ padicValNat 2 n + 1 := (by norm_num : 641 ∣ 2 ^ 32 + 1).trans hmul
    have h67d : 6700417 ∣ 2 ^ padicValNat 2 n + 1 := (by norm_num : 6700417 ∣ 2 ^ 32 + 1).trans hmul
    have h641n := dvd_n_of_dvd_two_pow_add_one h (by norm_num) (by norm_num) h641d
    have h67n := dvd_n_of_dvd_two_pow_add_one h prime_6700417 (by norm_num) h67d
    exact ⟨mem_S_of_mod3_eq_two h hS hq2 (by norm_num) (by norm_num) (by norm_num) h641n, h67n⟩
  · intro h128
    have hmul := odd_mul_pow_add_one (b := 2) (d := 64) (e := padicValNat 2 n) h128
    have h274d : 274177 ∣ 2 ^ padicValNat 2 n + 1 := (by norm_num : 274177 ∣ 2 ^ 64 + 1).trans hmul
    have h672d : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
      (by norm_num : 67280421310721 ∣ 2 ^ 64 + 1).trans hmul
    have h274n := dvd_n_of_dvd_two_pow_add_one h prime_274177 (by norm_num) h274d
    have h672n := dvd_n_of_dvd_two_pow_add_one h prime_67280421310721 (by norm_num) h672d
    exact ⟨h274n, mem_S_of_mod3_eq_two h hS hq2 prime_67280421310721 (by norm_num) (by norm_num) h672n⟩

theorem comp_dvd_S {n p q d : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hq2 : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hpS : p ∈ S) (hqp : q.Prime) (hqne2 : q ≠ 2) (hq3 : q % 3 = 2)
    (hmod : n.factorization p % (2 * d) = d) (hdvd : q ∣ p ^ d + 1) : q ∈ S := by
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨hpp, _, hpsq⟩ := (hS p).mp hpS
  have hppf : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p (by norm_num)).trans hpsq, hn⟩
  have h1 : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdvd.trans (odd_mul_pow_add_one hmod)
  exact mem_S_of_mod3_eq_two h hS hq2 hqp hqne2 hq3 (dvd_n_of_dvd_component h hppf hqp hqne2 h1)

theorem mod_pow_dvd {b d q : ℕ} (h : ((b : ZMod q) ^ d) + 1 = 0) : q ∣ b ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

theorem component_propagation {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hq2 : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0) :
    (257 ∈ S →
      (n.factorization 257 % 4 = 2 → 5 ∈ S) ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) ∧
    (65537 ∈ S →
      (n.factorization 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) ∧
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) := by
  refine ⟨fun h257 => ⟨?_, ?_, ?_, ?_⟩, fun h65 => ⟨?_, ?_, ?_⟩, fun h641 => ⟨?_, ?_⟩⟩
  · intro hm; exact comp_dvd_S (d := 2) h hS hq2 h257 (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)
  · intro hm; exact comp_dvd_S (d := 4) h hS hq2 h257 (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)
  · intro hm
    exact ⟨comp_dvd_S (d := 8) h hS hq2 h257 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char)),
      comp_dvd_S (d := 8) h hS hq2 h257 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))⟩
  · intro hm
    exact comp_dvd_S (d := 16) h hS hq2 h257 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))
  · intro hm
    exact ⟨comp_dvd_S (d := 2) h hS hq2 h65 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char)),
      comp_dvd_S (d := 2) h hS hq2 h65 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))⟩
  · intro hm
    exact comp_dvd_S (d := 4) h hS hq2 h65 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))
  · intro hm
    exact ⟨comp_dvd_S (d := 8) h hS hq2 h65 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char)),
      comp_dvd_S (d := 8) h hS hq2 h65 prime_311537 (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))⟩
  · intro hm
    exact ⟨comp_dvd_S (d := 4) h hS hq2 h641 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char)),
      comp_dvd_S (d := 4) h hS hq2 h641 prime_1034849 (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))⟩
  · intro hm
    exact comp_dvd_S (d := 8) h hS hq2 h641 (by norm_num) (by norm_num) (by norm_num) hm (mod_pow_dvd (by reduce_mod_char))

theorem five_sq_dvd_other_components {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (ha8 : padicValNat 2 n % 8 = 0) (h5S : 5 ∈ S) :
    5 ^ 2 ∣ ∏ q ∈ (n.primeFactors.erase 2).erase 5, (1 + q ^ n.factorization q) := by
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨_, _, h5sq⟩ := (hS 5).mp h5S
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have h5pf : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩
  have h5er : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h5pf⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.mul_prod_erase _ _ h5er, fact2_eq n] at E
  have h5_2a : ¬ 5 ∣ 1 + 2 ^ padicValNat 2 n := by
    intro hd
    have ha : padicValNat 2 n = 4 * (padicValNat 2 n / 4) := by omega
    rw [ha, pow_mul] at hd
    have hmod : (1 + (2 ^ 4) ^ (padicValNat 2 n / 4)) % 5 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    omega
  have h5_5e : ¬ 5 ∣ 1 + 5 ^ n.factorization 5 := by
    intro hd
    have he := fact_pos h5pf
    have : 5 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 5 (by omega))).mp hd
    omega
  have hcop1 : Nat.Coprime (5 ^ 2) (1 + 2 ^ padicValNat 2 n) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5_2a)
  have hcop2 : Nat.Coprime (5 ^ 2) (1 + 5 ^ n.factorization 5) :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5_5e)
  have h52n : 5 ^ 2 ∣ (1 + 2 ^ padicValNat 2 n) * ((1 + 5 ^ n.factorization 5) *
      ∏ q ∈ (n.primeFactors.erase 2).erase 5, (1 + q ^ n.factorization q)) := by
    rw [E]
    exact Dvd.dvd.mul_left h5sq 2
  exact hcop2.dvd_of_dvd_mul_left (hcop1.dvd_of_dvd_mul_left h52n)

theorem no5_simple_mod5 {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h5n : ¬ 5 ∣ n) (hp : p ∈ n.primeFactors) (he1 : n.factorization p = 1) : p % 5 ≠ 4 := by
  intro h4
  have h5p : 5 ∣ 1 + p ^ n.factorization p := by
    rw [he1, pow_one]
    omega
  exact h5n (dvd_n_of_dvd_component h hp (by norm_num) (by norm_num) h5p)

theorem no5_rep_mod4 {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hq2 : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h5n : ¬ 5 ∣ n) (hqS : q ∈ S) (hq3 : q % 3 = 2) (hq5 : q % 5 = 2 ∨ q % 5 = 3) :
    n.factorization q % 4 = 0 := by
  have hn : n ≠ 0 := h.2.ne'
  obtain ⟨hqp, _, hqsq⟩ := (hS q).mp hqS
  have hqpf : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqp, (dvd_pow_self q (by norm_num)).trans hqsq, hn⟩
  have hev : n.factorization q % 2 = 0 := hq2 q hqpf hq3
  by_contra hne
  have hm2 : n.factorization q % 4 = 2 := by omega
  have h5d : 5 ∣ q ^ 2 + 1 := by
    rcases hq5 with h2 | h3
    · have : (q ^ 2 + 1) % 5 = 0 := by rw [Nat.add_mod, Nat.pow_mod, h2]
      exact Nat.dvd_of_mod_eq_zero this
    · have : (q ^ 2 + 1) % 5 = 0 := by rw [Nat.add_mod, Nat.pow_mod, h3]
      exact Nat.dvd_of_mod_eq_zero this
  have h5c : 5 ∣ 1 + q ^ n.factorization q := by
    rw [add_comm]
    exact h5d.trans (odd_mul_pow_add_one (d := 2) hm2)
  exact h5n (dvd_n_of_dvd_component h hqpf (by norm_num) (by norm_num) h5c)

-- Section 4. Sharper telescoping, Bernoulli tail, and exact-prime weight bounds.

theorem card_odd_even_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hcard : n.primeFactors.card % 2 = 1) (ha2 : padicValNat 2 n % 2 = 0) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
    have := card_odd_primeFactors_le h
    rwa [Finset.filter_ne'] at this
  have hce := Finset.card_erase_add_one h2pf
  omega

theorem tele6_step {x : ℚ} (hx : 11 ≤ x) :
    (1 + 1 / x ^ 2) * (1 + 1 / (6 * x)) ≤ 1 + 1 / (6 * (x - 6)) := by
  have hx0 : 0 < x := by linarith
  have hx6 : 0 < x - 6 := by linarith
  have e : (1 + 1 / (6 * (x - 6))) - (1 + 1 / x ^ 2) * (1 + 1 / (6 * x)) =
      (35 * x + 6) / (6 * x ^ 3 * (x - 6)) := by
    field_simp
    ring
  have hpos : 0 ≤ (35 * x + 6) / (6 * x ^ 3 * (x - 6)) := div_nonneg (by linarith) (by positivity)
  linarith

theorem tele6 (T : Finset ℕ) : ∀ Y : ℕ, 11 ≤ Y → (∀ u ∈ T, u % 6 = 5 ∧ Y ≤ u) →
    ∏ u ∈ T, (1 + 1 / (u : ℚ) ^ 2) ≤ 1 + 1 / (6 * ((Y : ℚ) - 6)) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro Y hY _
    rw [Finset.prod_empty]
    have hY6 : (0 : ℚ) < (Y : ℚ) - 6 := by
      have : (11 : ℚ) ≤ Y := by exact_mod_cast hY
      linarith
    have : (0 : ℚ) ≤ 1 / (6 * ((Y : ℚ) - 6)) := by positivity
    linarith
  | insert a s hmin ih =>
    intro Y hY hT
    have ha := hT a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hmin a h)
    rw [Finset.prod_insert has]
    have hs : ∀ u ∈ s, u % 6 = 5 ∧ a + 6 ≤ u := fun u hu => by
      have h1 := hT u (Finset.mem_insert_of_mem hu)
      have h2 := hmin u hu
      omega
    have h1 := ih (a + 6) (by omega) hs
    have ha11 : (11 : ℚ) ≤ a := by exact_mod_cast (by omega : 11 ≤ a)
    have hYa : (Y : ℚ) ≤ a := by exact_mod_cast ha.2
    have hY11 : (11 : ℚ) ≤ Y := by exact_mod_cast hY
    have hstep := tele6_step ha11
    have h2 : 1 / (6 * ((a : ℚ) - 6)) ≤ 1 / (6 * ((Y : ℚ) - 6)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h3 : (1 + 1 / (a : ℚ) ^ 2) * ∏ u ∈ s, (1 + 1 / (u : ℚ) ^ 2) ≤
        (1 + 1 / (a : ℚ) ^ 2) * (1 + 1 / (6 * (a : ℚ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (((a + 6 : ℕ) : ℚ) - 6) = (a : ℚ) := by push_cast; ring
      rwa [this] at h1
    linarith

theorem tele30_step {x : ℚ} (hx : 40 ≤ x) :
    (1 + 1 / x ^ 2) * (1 + 1 / (30 * x)) ≤ 1 + 1 / (30 * (x - 30)) := by
  have hx0 : 0 < x := by linarith
  have hx30 : 0 < x - 30 := by linarith
  have e : (1 + 1 / (30 * (x - 30))) - (1 + 1 / x ^ 2) * (1 + 1 / (30 * x)) =
      (899 * x + 30) / (30 * x ^ 3 * (x - 30)) := by
    field_simp
    ring
  have hpos : 0 ≤ (899 * x + 30) / (30 * x ^ 3 * (x - 30)) := div_nonneg (by linarith) (by positivity)
  linarith

theorem tele30 (T : Finset ℕ) : ∀ Y : ℕ, 40 ≤ Y → (∀ u ∈ T, u % 30 = 19 ∧ Y ≤ u) →
    ∏ u ∈ T, (1 + 1 / (u : ℚ) ^ 2) ≤ 1 + 1 / (30 * ((Y : ℚ) - 30)) := by
  induction T using Finset.induction_on_min with
  | empty =>
    intro Y hY _
    rw [Finset.prod_empty]
    have hY30 : (0 : ℚ) < (Y : ℚ) - 30 := by
      have : (40 : ℚ) ≤ Y := by exact_mod_cast hY
      linarith
    have : (0 : ℚ) ≤ 1 / (30 * ((Y : ℚ) - 30)) := by positivity
    linarith
  | insert a s hmin ih =>
    intro Y hY hT
    have ha := hT a (Finset.mem_insert_self a s)
    have has : a ∉ s := fun h => lt_irrefl a (hmin a h)
    rw [Finset.prod_insert has]
    have hs : ∀ u ∈ s, u % 30 = 19 ∧ a + 30 ≤ u := fun u hu => by
      have h1 := hT u (Finset.mem_insert_of_mem hu)
      have h2 := hmin u hu
      omega
    have h1 := ih (a + 30) (by omega) hs
    have ha40 : (40 : ℚ) ≤ a := by exact_mod_cast (by omega : 40 ≤ a)
    have hYa : (Y : ℚ) ≤ a := by exact_mod_cast ha.2
    have hY40 : (40 : ℚ) ≤ Y := by exact_mod_cast hY
    have hstep := tele30_step ha40
    have h2 : 1 / (30 * ((a : ℚ) - 30)) ≤ 1 / (30 * ((Y : ℚ) - 30)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h3 : (1 + 1 / (a : ℚ) ^ 2) * ∏ u ∈ s, (1 + 1 / (u : ℚ) ^ 2) ≤
        (1 + 1 / (a : ℚ) ^ 2) * (1 + 1 / (30 * (a : ℚ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (((a + 30 : ℕ) : ℚ) - 30) = (a : ℚ) := by push_cast; ring
      rwa [this] at h1
    linarith

theorem pow_one_add_inv_le {X : ℕ} (hX : 0 < X) : ∀ m : ℕ, m < X →
    (1 + 1 / (X : ℚ)) ^ m ≤ (X : ℚ) / ((X : ℚ) - (m : ℚ)) := by
  have key : ∀ m : ℕ, (1 - (m : ℚ) / (X : ℚ)) * (1 + 1 / (X : ℚ)) ^ m ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hXq : (0 : ℚ) < X := by exact_mod_cast hX
      have hpow0 : (0 : ℚ) ≤ (1 + 1 / (X : ℚ)) ^ m := by positivity
      have halg : (1 - ((m + 1 : ℕ) : ℚ) / (X : ℚ)) * (1 + 1 / (X : ℚ)) =
          (1 - (m : ℚ) / (X : ℚ)) - ((m + 1 : ℚ) / (X : ℚ) ^ 2) := by
        push_cast
        field_simp
        ring
      have hstep : (1 - ((m + 1 : ℕ) : ℚ) / (X : ℚ)) * (1 + 1 / (X : ℚ)) ≤ 1 - (m : ℚ) / (X : ℚ) := by
        rw [halg]
        have : (0 : ℚ) ≤ (m + 1 : ℚ) / (X : ℚ) ^ 2 := by positivity
        linarith
      calc (1 - ((m + 1 : ℕ) : ℚ) / (X : ℚ)) * ((1 + 1 / (X : ℚ)) ^ m * (1 + 1 / (X : ℚ)))
          = ((1 - ((m + 1 : ℕ) : ℚ) / (X : ℚ)) * (1 + 1 / (X : ℚ))) * (1 + 1 / (X : ℚ)) ^ m := by ring
        _ ≤ (1 - (m : ℚ) / (X : ℚ)) * (1 + 1 / (X : ℚ)) ^ m :=
            mul_le_mul_of_nonneg_right hstep hpow0
        _ ≤ 1 := ih
  intro m hm
  have hXq : (0 : ℚ) < X := by exact_mod_cast hX
  have hXm : (0 : ℚ) < (X : ℚ) - (m : ℚ) := by
    have : (m : ℚ) < X := by exact_mod_cast hm
    linarith
  have hpos : (0 : ℚ) < 1 - (m : ℚ) / (X : ℚ) := by
    rw [sub_pos, div_lt_one hXq]
    exact_mod_cast hm
  have h1 := (le_div_iff₀' hpos).mpr (key m)
  have heq : 1 / (1 - (m : ℚ) / (X : ℚ)) = (X : ℚ) / ((X : ℚ) - (m : ℚ)) := by
    field_simp
  rwa [heq] at h1

theorem finset_prod_le_list_prod (T : Finset ℕ) (L : List ℕ) (f : ℕ → ℚ)
    (hnd : L.Nodup) (hsub : ∀ x ∈ T, x ∈ L) (hf : ∀ x ∈ L, 1 ≤ f x) :
    ∏ x ∈ T, f x ≤ (L.map f).prod := by
  have hsub' : T ⊆ L.toFinset := fun x hx => List.mem_toFinset.mpr (hsub x hx)
  calc ∏ x ∈ T, f x ≤ ∏ x ∈ L.toFinset, f x :=
        prod_le_of_subset_rat f hsub' (fun x hx => hf x (List.mem_toFinset.mp hx))
    _ = (L.map f).prod := by rw [List.prod_toFinset f hnd]

-- Section 5. Exact prime lists and chunked rational product bounds.

theorem prod_p2_all_c0 : ([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10580891 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_all_c1 : ([137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 1000391 / 1000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_all : ([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10585029 / 10000000 := by

  have hsplit : [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] = [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131] ++ [137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p2_all_c0

  have hp0 : (0 : ℚ) ≤ ([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p2_all_c1

  have hp1 : (0 : ℚ) ≤ ([137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ (10580891 / 10000000 : ℚ) := hc0

  have ha1 : (([5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) * (([137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) ≤ ((10580891 / 10000000 : ℚ)) * ((1000391 / 1000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have hfin : ((10580891 / 10000000 : ℚ)) * ((1000391 / 1000000 : ℚ)) ≤ 10585029 / 10000000 := by norm_num

  have hlast := le_trans ha1 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p2_no11_c0 : ([5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 5247361 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_no11_c1 : ([149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10003377 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_no11 : ([5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10498267 / 10000000 := by

  have hsplit : [5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] = [5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137] ++ [149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p2_no11_c0

  have hp0 : (0 : ℚ) ≤ ([5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p2_no11_c1

  have hp1 : (0 : ℚ) ≤ ([149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ (5247361 / 5000000 : ℚ) := hc0

  have ha1 : (([5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) * (([149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) ≤ ((5247361 / 5000000 : ℚ)) * ((10003377 / 10000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have hfin : ((5247361 / 5000000 : ℚ)) * ((10003377 / 10000000 : ℚ)) ≤ 10498267 / 10000000 := by norm_num

  have hlast := le_trans ha1 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p2_no5_c0 : ([11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 5102577 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_no5_c1 : ([139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10004339 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p2_no5 : ([11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ 10209583 / 10000000 := by

  have hsplit : [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293] = [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137] ++ [139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p2_no5_c0

  have hp0 : (0 : ℚ) ≤ ([11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p2_no5_c1

  have hp1 : (0 : ℚ) ≤ ([139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod ≤ (5102577 / 5000000 : ℚ) := hc0

  have ha1 : (([11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) * (([139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293].map (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)).prod) ≤ ((5102577 / 5000000 : ℚ)) * ((10004339 / 10000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have hfin : ((5102577 / 5000000 : ℚ)) * ((10004339 / 10000000 : ℚ)) ≤ 10209583 / 10000000 := by norm_num

  have hlast := le_trans ha1 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p1_131_c0 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8011223 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c1 : ([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10687401 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c2 : ([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 647443 / 625000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c3 : ([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10241571 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c4 : ([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5089841 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c5 : ([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 1014067 / 1000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_131_c6 : ([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2516593 / 2500000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

set_option maxRecDepth 200000 in
theorem prod_p1_131 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 188783 / 100000 := by

  have hsplit : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741] = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193] ++ [199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433] ++ [439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709] ++ [727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997] ++ [1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279] ++ [1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579] ++ [1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p1_131_c0

  have hp0 : (0 : ℚ) ≤ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p1_131_c1

  have hp1 : (0 : ℚ) ≤ ([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc2 := prod_p1_131_c2

  have hp2 : (0 : ℚ) ≤ ([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc3 := prod_p1_131_c3

  have hp3 : (0 : ℚ) ≤ ([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc4 := prod_p1_131_c4

  have hp4 : (0 : ℚ) ≤ ([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc5 := prod_p1_131_c5

  have hp5 : (0 : ℚ) ≤ ([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc6 := prod_p1_131_c6

  have hp6 : (0 : ℚ) ≤ ([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (8011223 / 5000000 : ℚ) := hc0

  have ha1 : (([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have ha2 : ((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ)) := mul_le_mul ha1 hc2 hp2 (by positivity)

  have ha3 : (((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ)) := mul_le_mul ha2 hc3 hp3 (by positivity)

  have ha4 : ((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ)) := mul_le_mul ha3 hc4 hp4 (by positivity)

  have ha5 : (((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ)) := mul_le_mul ha4 hc5 hp5 (by positivity)

  have ha6 : ((((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ))) * ((2516593 / 2500000 : ℚ)) := mul_le_mul ha5 hc6 hp6 (by positivity)

  have hfin : (((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ))) * ((2516593 / 2500000 : ℚ)) ≤ 188783 / 100000 := by norm_num

  have hlast := le_trans ha6 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p1_146_c0 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8011223 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c1 : ([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10687401 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c2 : ([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 647443 / 625000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c3 : ([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10241571 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c4 : ([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5089841 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c5 : ([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 1014067 / 1000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c6 : ([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5058573 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_146_c7 : ([1867, 1873, 1879, 1933, 1951, 1987].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 1003139 / 1000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

set_option maxRecDepth 200000 in
theorem prod_p1_146 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 9516539 / 5000000 := by

  have hsplit : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987] = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193] ++ [199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433] ++ [439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709] ++ [727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997] ++ [1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279] ++ [1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579] ++ [1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861] ++ [1867, 1873, 1879, 1933, 1951, 1987] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p1_146_c0

  have hp0 : (0 : ℚ) ≤ ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p1_146_c1

  have hp1 : (0 : ℚ) ≤ ([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc2 := prod_p1_146_c2

  have hp2 : (0 : ℚ) ≤ ([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc3 := prod_p1_146_c3

  have hp3 : (0 : ℚ) ≤ ([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc4 := prod_p1_146_c4

  have hp4 : (0 : ℚ) ≤ ([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc5 := prod_p1_146_c5

  have hp5 : (0 : ℚ) ≤ ([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc6 := prod_p1_146_c6

  have hp6 : (0 : ℚ) ≤ ([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc7 := prod_p1_146_c7

  have hp7 : (0 : ℚ) ≤ ([1867, 1873, 1879, 1933, 1951, 1987].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (8011223 / 5000000 : ℚ) := hc0

  have ha1 : (([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have ha2 : ((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ)) := mul_le_mul ha1 hc2 hp2 (by positivity)

  have ha3 : (((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ)) := mul_le_mul ha2 hc3 hp3 (by positivity)

  have ha4 : ((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ)) := mul_le_mul ha3 hc4 hp4 (by positivity)

  have ha5 : (((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ)) := mul_le_mul ha4 hc5 hp5 (by positivity)

  have ha6 : ((((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ))) * ((5058573 / 5000000 : ℚ)) := mul_le_mul ha5 hc6 hp6 (by positivity)

  have ha7 : (((((((([7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1867, 1873, 1879, 1933, 1951, 1987].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ))) * ((5058573 / 5000000 : ℚ))) * ((1003139 / 1000000 : ℚ)) := mul_le_mul ha6 hc7 hp7 (by positivity)

  have hfin : ((((((((8011223 / 5000000 : ℚ)) * ((10687401 / 10000000 : ℚ))) * ((647443 / 625000 : ℚ))) * ((10241571 / 10000000 : ℚ))) * ((5089841 / 5000000 : ℚ))) * ((1014067 / 1000000 : ℚ))) * ((5058573 / 5000000 : ℚ))) * ((1003139 / 1000000 : ℚ)) ≤ 9516539 / 5000000 := by norm_num

  have hlast := le_trans ha7 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p1_no5_c0 : ([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 7520983 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c1 : ([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 1313127 / 1250000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c2 : ([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10269639 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c3 : ([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2544221 / 2500000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c4 : ([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10128823 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c5 : ([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10102161 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c6 : ([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2521067 / 2500000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c7 : ([2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5035973 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c8 : ([3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10061647 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no5_c9 : ([3463, 3511, 3517, 3541, 3547, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10019831 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

set_option maxRecDepth 200000 in
theorem prod_p1_no5 : ([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2162927 / 1250000 := by

  have hsplit : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] = [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271] ++ [277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601] ++ [607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967] ++ [991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321] ++ [1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753] ++ [1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161] ++ [2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593] ++ [2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001] ++ [3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457] ++ [3463, 3511, 3517, 3541, 3547, 3571, 3583] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p1_no5_c0

  have hp0 : (0 : ℚ) ≤ ([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p1_no5_c1

  have hp1 : (0 : ℚ) ≤ ([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc2 := prod_p1_no5_c2

  have hp2 : (0 : ℚ) ≤ ([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc3 := prod_p1_no5_c3

  have hp3 : (0 : ℚ) ≤ ([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc4 := prod_p1_no5_c4

  have hp4 : (0 : ℚ) ≤ ([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc5 := prod_p1_no5_c5

  have hp5 : (0 : ℚ) ≤ ([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc6 := prod_p1_no5_c6

  have hp6 : (0 : ℚ) ≤ ([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc7 := prod_p1_no5_c7

  have hp7 : (0 : ℚ) ≤ ([2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc8 := prod_p1_no5_c8

  have hp8 : (0 : ℚ) ≤ ([3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc9 := prod_p1_no5_c9

  have hp9 : (0 : ℚ) ≤ ([3463, 3511, 3517, 3541, 3547, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (7520983 / 5000000 : ℚ) := hc0

  have ha1 : (([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have ha2 : ((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ)) := mul_le_mul ha1 hc2 hp2 (by positivity)

  have ha3 : (((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ)) := mul_le_mul ha2 hc3 hp3 (by positivity)

  have ha4 : ((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ)) := mul_le_mul ha3 hc4 hp4 (by positivity)

  have ha5 : (((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ)) := mul_le_mul ha4 hc5 hp5 (by positivity)

  have ha6 : ((((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ))) * ((2521067 / 2500000 : ℚ)) := mul_le_mul ha5 hc6 hp6 (by positivity)

  have ha7 : (((((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ))) * ((2521067 / 2500000 : ℚ))) * ((5035973 / 5000000 : ℚ)) := mul_le_mul ha6 hc7 hp7 (by positivity)

  have ha8 : ((((((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ))) * ((2521067 / 2500000 : ℚ))) * ((5035973 / 5000000 : ℚ))) * ((10061647 / 10000000 : ℚ)) := mul_le_mul ha7 hc8 hp8 (by positivity)

  have ha9 : (((((((((([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3463, 3511, 3517, 3541, 3547, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ))) * ((2521067 / 2500000 : ℚ))) * ((5035973 / 5000000 : ℚ))) * ((10061647 / 10000000 : ℚ))) * ((10019831 / 10000000 : ℚ)) := mul_le_mul ha8 hc9 hp9 (by positivity)

  have hfin : ((((((((((7520983 / 5000000 : ℚ)) * ((1313127 / 1250000 : ℚ))) * ((10269639 / 10000000 : ℚ))) * ((2544221 / 2500000 : ℚ))) * ((10128823 / 10000000 : ℚ))) * ((10102161 / 10000000 : ℚ))) * ((2521067 / 2500000 : ℚ))) * ((5035973 / 5000000 : ℚ))) * ((10061647 / 10000000 : ℚ))) * ((10019831 / 10000000 : ℚ)) ≤ 2162927 / 1250000 := by norm_num

  have hlast := le_trans ha9 hfin

  simpa only [mul_assoc] using hlast

theorem prod_p1_no7_c0 : ([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 14090091 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c1 : ([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10658187 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c2 : ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5174881 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c3 : ([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10237639 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c4 : ([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 254437 / 250000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c5 : ([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5069583 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c6 : ([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10116231 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c7 : ([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5049157 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c8 : ([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5042523 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c9 : ([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5037231 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c10 : ([2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 5032989 / 5000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c11 : ([3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 10059557 / 10000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

theorem prod_p1_no7_c12 : ([3529, 3541, 3547, 3559, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 1001689 / 1000000 := by
  simp only [List.map, List.prod_cons, List.prod_nil]
  norm_num

set_option maxRecDepth 200000 in
theorem prod_p1_no7 : ([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8643207 / 5000000 := by

  have hsplit : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] = [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199] ++ [211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439] ++ [457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727] ++ [733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009] ++ [1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291] ++ [1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597] ++ [1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867] ++ [1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203] ++ [2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539] ++ [2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833] ++ [2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217] ++ [3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517] ++ [3529, 3541, 3547, 3559, 3571, 3583] := rfl

  rw [hsplit]

  simp only [List.map_append, List.prod_append]

  have hc0 := prod_p1_no7_c0

  have hp0 : (0 : ℚ) ≤ ([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc1 := prod_p1_no7_c1

  have hp1 : (0 : ℚ) ≤ ([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc2 := prod_p1_no7_c2

  have hp2 : (0 : ℚ) ≤ ([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc3 := prod_p1_no7_c3

  have hp3 : (0 : ℚ) ≤ ([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc4 := prod_p1_no7_c4

  have hp4 : (0 : ℚ) ≤ ([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc5 := prod_p1_no7_c5

  have hp5 : (0 : ℚ) ≤ ([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc6 := prod_p1_no7_c6

  have hp6 : (0 : ℚ) ≤ ([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc7 := prod_p1_no7_c7

  have hp7 : (0 : ℚ) ≤ ([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc8 := prod_p1_no7_c8

  have hp8 : (0 : ℚ) ≤ ([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc9 := prod_p1_no7_c9

  have hp9 : (0 : ℚ) ≤ ([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc10 := prod_p1_no7_c10

  have hp10 : (0 : ℚ) ≤ ([2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc11 := prod_p1_no7_c11

  have hp11 : (0 : ℚ) ≤ ([3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have hc12 := prod_p1_no7_c12

  have hp12 : (0 : ℚ) ≤ ([3529, 3541, 3547, 3559, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod := List.prod_nonneg (by intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; positivity)

  have ha0 : ([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ (14090091 / 10000000 : ℚ) := hc0

  have ha1 : (([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ)) := mul_le_mul ha0 hc1 hp1 (by positivity)

  have ha2 : ((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ)) := mul_le_mul ha1 hc2 hp2 (by positivity)

  have ha3 : (((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ)) := mul_le_mul ha2 hc3 hp3 (by positivity)

  have ha4 : ((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ)) := mul_le_mul ha3 hc4 hp4 (by positivity)

  have ha5 : (((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ)) := mul_le_mul ha4 hc5 hp5 (by positivity)

  have ha6 : ((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ)) := mul_le_mul ha5 hc6 hp6 (by positivity)

  have ha7 : (((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ)) := mul_le_mul ha6 hc7 hp7 (by positivity)

  have ha8 : ((((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ)) := mul_le_mul ha7 hc8 hp8 (by positivity)

  have ha9 : (((((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ))) * ((5037231 / 5000000 : ℚ)) := mul_le_mul ha8 hc9 hp9 (by positivity)

  have ha10 : ((((((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ))) * ((5037231 / 5000000 : ℚ))) * ((5032989 / 5000000 : ℚ)) := mul_le_mul ha9 hc10 hp10 (by positivity)

  have ha11 : (((((((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ ((((((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ))) * ((5037231 / 5000000 : ℚ))) * ((5032989 / 5000000 : ℚ))) * ((10059557 / 10000000 : ℚ)) := mul_le_mul ha10 hc11 hp11 (by positivity)

  have ha12 : ((((((((((((([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) * (([211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod)) * (([3529, 3541, 3547, 3559, 3571, 3583].map (fun h : ℕ => 1 + 1 / (h : ℚ))).prod) ≤ (((((((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ))) * ((5037231 / 5000000 : ℚ))) * ((5032989 / 5000000 : ℚ))) * ((10059557 / 10000000 : ℚ))) * ((1001689 / 1000000 : ℚ)) := mul_le_mul ha11 hc12 hp12 (by positivity)

  have hfin : (((((((((((((14090091 / 10000000 : ℚ)) * ((10658187 / 10000000 : ℚ))) * ((5174881 / 5000000 : ℚ))) * ((10237639 / 10000000 : ℚ))) * ((254437 / 250000 : ℚ))) * ((5069583 / 5000000 : ℚ))) * ((10116231 / 10000000 : ℚ))) * ((5049157 / 5000000 : ℚ))) * ((5042523 / 5000000 : ℚ))) * ((5037231 / 5000000 : ℚ))) * ((5032989 / 5000000 : ℚ))) * ((10059557 / 10000000 : ℚ))) * ((1001689 / 1000000 : ℚ)) ≤ 8643207 / 5000000 := by norm_num

  have hlast := le_trans ha12 hfin

  simpa only [mul_assoc] using hlast

-- Section 6. Completeness and ordering of exact prime lists.

theorem prime_sieve_300 {u : ℕ} (hu : u.Prime) :
    ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17)) = true := by
  have key : ∀ s : ℕ, s.Prime → (u % s != 0 || u == s) = true := by
    intro s hs
    by_cases h : u % s = 0
    · have := (Nat.prime_dvd_prime_iff_eq hs hu).mp (Nat.dvd_of_mod_eq_zero h)
      simp [this]
    · simp [h]
  simp [key 5 (by norm_num), key 7 (by norm_num), key 11 (by norm_num), key 13 (by norm_num), key 17 (by norm_num)]

theorem prime_sieve_3600 {u : ℕ} (hu : u.Prime) :
    ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) && (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) && (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) && (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53) && (u % 59 != 0 || u == 59)) = true := by
  have key : ∀ s : ℕ, s.Prime → (u % s != 0 || u == s) = true := by
    intro s hs
    by_cases h : u % s = 0
    · have := (Nat.prime_dvd_prime_iff_eq hs hu).mp (Nat.dvd_of_mod_eq_zero h)
      simp [this]
    · simp [h]
  simp [key 5 (by norm_num), key 7 (by norm_num), key 11 (by norm_num), key 13 (by norm_num), key 17 (by norm_num), key 19 (by norm_num), key 23 (by norm_num), key 29 (by norm_num), key 31 (by norm_num), key 37 (by norm_num), key 41 (by norm_num), key 43 (by norm_num), key 47 (by norm_num), key 53 (by norm_num), key 59 (by norm_num)]

theorem p2_all_nodup : [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].Nodup := by decide
theorem p2_no11_nodup : [5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293].Nodup := by decide
theorem p2_no5_nodup : [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293].Nodup := by decide

theorem p2_all_complete : ∀ i < 50,
    let u := 6 * i + 5
    ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17)) = true → u ∈ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] := by decide

theorem p2_no5_complete : ∀ i < 50,
    let u := 6 * i + 5
    ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17)) = true → u ≠ 5 → u ∈ [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293] := by decide

theorem p2_no5_19_complete : ∀ i < 10,
    let u := 30 * i + 19
    ((u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17)) = true → u ∈ [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293] := by decide

set_option maxRecDepth 200000 in
theorem p1_2000_pairwise : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999].Pairwise (· < ·) := by decide

set_option maxRecDepth 200000 in
theorem p1_2000_pos : ∀ h ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999], 0 < h ∧ h < 2000 := by decide

set_option maxRecDepth 200000 in
theorem p1_2000_len : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999].length = 148 := by decide

set_option maxRecDepth 200000 in
theorem p1_2000_complete : ∀ i < 334,
    let u := 6 * i + 1
    (7 ≤ u && (u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) && (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) && (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) && (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53) && (u % 59 != 0 || u == 59)) = true → u ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999] := by decide

set_option maxRecDepth 200000 in
theorem p1_no5_pairwise : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].Pairwise (· < ·) := by decide

set_option maxRecDepth 200000 in
theorem p1_no5_pos : ∀ h ∈ [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583], 0 < h ∧ h < 3600 := by decide

set_option maxRecDepth 200000 in
theorem p1_no5_len : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].length = 187 := by decide

set_option maxRecDepth 200000 in
theorem p1_no5_complete : ∀ i < 600,
    let u := 6 * i + 1
    (7 ≤ u && u % 5 != 4 && (u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) && (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) && (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) && (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53) && (u % 59 != 0 || u == 59)) = true → u ∈ [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] := by decide

set_option maxRecDepth 200000 in
theorem p1_no7_pairwise : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].Pairwise (· < ·) := by decide

set_option maxRecDepth 200000 in
theorem p1_no7_pos : ∀ h ∈ [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583], 0 < h ∧ h < 3600 := by decide

set_option maxRecDepth 200000 in
theorem p1_no7_len : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].length = 246 := by decide

set_option maxRecDepth 200000 in
theorem p1_no7_complete : ∀ i < 600,
    let u := 6 * i + 1
    (13 ≤ u && (u % 5 != 0 || u == 5) && (u % 7 != 0 || u == 7) && (u % 11 != 0 || u == 11) && (u % 13 != 0 || u == 13) && (u % 17 != 0 || u == 17) && (u % 19 != 0 || u == 19) && (u % 23 != 0 || u == 23) && (u % 29 != 0 || u == 29) && (u % 31 != 0 || u == 31) && (u % 37 != 0 || u == 37) && (u % 41 != 0 || u == 41) && (u % 43 != 0 || u == 43) && (u % 47 != 0 || u == 47) && (u % 53 != 0 || u == 53) && (u % 59 != 0 || u == 59)) = true → u ∈ [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] := by decide

-- Section 7. Lower-bound theorems for H1, H2, and H3.

theorem c2_all_bound (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime ∧ u % 6 = 5) :
    ∏ u ∈ U, (1 + 1 / (u : ℚ) ^ 2) ≤ (10585029 / 10000000 : ℚ) * (1765 / 1764) := by
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun u => u < 300)]
  have hlow : ∏ u ∈ U.filter (fun u => u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ 10585029 / 10000000 := by
    refine le_trans (finset_prod_le_list_prod _ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)
      p2_all_nodup ?_ (fun q _ => le_add_of_nonneg_right (by positivity))) prod_p2_all
    intro u hu
    obtain ⟨huU, hlt⟩ := Finset.mem_filter.mp hu
    obtain ⟨hup, hu6⟩ := hU u huU
    have heq : 6 * (u / 6) + 5 = u := by omega
    rw [← heq]
    exact p2_all_complete (u / 6) (by omega) (by rw [heq]; exact prime_sieve_300 hup)
  have hhigh : ∏ u ∈ U.filter (fun u => ¬ u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ 1765 / 1764 := by
    have ht := tele6 (U.filter (fun u => ¬ u < 300)) 300 (by norm_num) (fun u hu => by
      obtain ⟨huU, hge⟩ := Finset.mem_filter.mp hu
      exact ⟨(hU u huU).2, by omega⟩)
    linarith [show (1 : ℚ) + 1 / (6 * ((300 : ℚ) - 6)) = 1765 / 1764 by norm_num]
  exact mul_le_mul hlow hhigh (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem c2_no11_bound (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime ∧ u % 6 = 5 ∧ u ≠ 11) :
    ∏ u ∈ U, (1 + 1 / (u : ℚ) ^ 2) ≤ (10498267 / 10000000 : ℚ) * (1765 / 1764) := by
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun u => u < 300)]
  have hlow : ∏ u ∈ U.filter (fun u => u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ 10498267 / 10000000 := by
    refine le_trans (finset_prod_le_list_prod _ [5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)
      p2_no11_nodup ?_ (fun q _ => le_add_of_nonneg_right (by positivity))) prod_p2_no11
    intro u hu
    obtain ⟨huU, hlt⟩ := Finset.mem_filter.mp hu
    obtain ⟨hup, hu6, hu11⟩ := hU u huU
    have heq : 6 * (u / 6) + 5 = u := by omega
    have hmem : u ∈ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] := by
      rw [← heq]
      exact p2_all_complete (u / 6) (by omega) (by rw [heq]; exact prime_sieve_300 hup)
    have hdiff : ∀ x ∈ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293], x ≠ 11 → x ∈ [5, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293] := by decide
    exact hdiff u hmem hu11
  have hhigh : ∏ u ∈ U.filter (fun u => ¬ u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ 1765 / 1764 := by
    have ht := tele6 (U.filter (fun u => ¬ u < 300)) 300 (by norm_num) (fun u hu => by
      obtain ⟨huU, hge⟩ := Finset.mem_filter.mp hu
      exact ⟨(hU u huU).2.1, by omega⟩)
    linarith [show (1 : ℚ) + 1 / (6 * ((300 : ℚ) - 6)) = 1765 / 1764 by norm_num]
  exact mul_le_mul hlow hhigh (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem c2_no5_bound (U : Finset ℕ) (hU : ∀ u ∈ U, u.Prime ∧ u ≠ 5 ∧ (u % 6 = 5 ∨ u % 30 = 19)) :
    ∏ u ∈ U, (1 + 1 / (u : ℚ) ^ 2) ≤
      (10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not U (fun u => u < 300)]
  have hlow : ∏ u ∈ U.filter (fun u => u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ 10209583 / 10000000 := by
    refine le_trans (finset_prod_le_list_prod _ [11, 17, 19, 23, 29, 41, 47, 53, 59, 71, 79, 83, 89, 101, 107, 109, 113, 131, 137, 139, 149, 167, 173, 179, 191, 197, 199, 227, 229, 233, 239, 251, 257, 263, 269, 281, 293] (fun h : ℕ => 1 + 1 / (h : ℚ) ^ 2)
      p2_no5_nodup ?_ (fun q _ => le_add_of_nonneg_right (by positivity))) prod_p2_no5
    intro u hu
    obtain ⟨huU, hlt⟩ := Finset.mem_filter.mp hu
    obtain ⟨hup, hu5, hmod⟩ := hU u huU
    rcases hmod with h6 | h30
    · have heq : 6 * (u / 6) + 5 = u := by omega
      rw [← heq]
      exact p2_no5_complete (u / 6) (by omega) (by rw [heq]; exact prime_sieve_300 hup) (by omega)
    · have heq : 30 * (u / 30) + 19 = u := by omega
      rw [← heq]
      exact p2_no5_19_complete (u / 30) (by omega) (by rw [heq]; exact prime_sieve_300 hup)
  have hhigh : ∏ u ∈ U.filter (fun u => ¬ u < 300), (1 + 1 / (u : ℚ) ^ 2) ≤ (1765 / 1764) * (8101 / 8100) := by
    set V := U.filter (fun u => ¬ u < 300)
    rw [← Finset.prod_filter_mul_prod_filter_not V (fun u => u % 6 = 5)]
    have hv1 : ∏ u ∈ V.filter (fun u => u % 6 = 5), (1 + 1 / (u : ℚ) ^ 2) ≤ 1765 / 1764 := by
      have ht := tele6 (V.filter (fun u => u % 6 = 5)) 300 (by norm_num) (fun u hu => by
        obtain ⟨huV, h6⟩ := Finset.mem_filter.mp hu
        obtain ⟨_, hge⟩ := Finset.mem_filter.mp huV
        exact ⟨h6, by omega⟩)
      linarith [show (1 : ℚ) + 1 / (6 * ((300 : ℚ) - 6)) = 1765 / 1764 by norm_num]
    have hv2 : ∏ u ∈ V.filter (fun u => ¬ u % 6 = 5), (1 + 1 / (u : ℚ) ^ 2) ≤ 8101 / 8100 := by
      have ht := tele30 (V.filter (fun u => ¬ u % 6 = 5)) 300 (by norm_num) (fun u hu => by
        obtain ⟨huV, hnot6⟩ := Finset.mem_filter.mp hu
        obtain ⟨huU, hge⟩ := Finset.mem_filter.mp huV
        have h30 : u % 30 = 19 := by
          rcases (hU u huU).2.2 with h6 | h30
          · exact absurd h6 hnot6
          · exact h30
        exact ⟨h30, by omega⟩)
      linarith [show (1 : ℚ) + 1 / (30 * ((300 : ℚ) - 30)) = 8101 / 8100 by norm_num]
    exact mul_le_mul hv1 hv2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  exact mul_le_mul hlow hhigh (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem two_factor_le {a : ℕ} (ha : 125 ≤ a) :
    1 + 1 / (2 : ℚ) ^ a ≤ 1048577 / 1048576 := by
  have h2a : (1048576 : ℚ) ≤ (2 : ℚ) ^ a := by
    have : 2 ^ 20 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1048576) h2a
  linarith

theorem bound_5S {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) (h5S : 5 ∈ S)
    (hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z) :
    136 ≤ padicValNat 2 n ∧ (¬ 11 ∣ n → 152 ≤ padicValNat 2 n) := by
  have hn : n ≠ 0 := h.2.ne'
  set T := n.primeFactors.erase 2
  have hTmem : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∈ n.primeFactors := by
    intro q hq
    have hq1 := Finset.mem_of_mem_erase hq
    refine ⟨Nat.prime_of_mem_primeFactors hq1, Finset.ne_of_mem_erase hq, ?_, hq1⟩
    rintro rfl
    exact h3n (Nat.dvd_of_mem_primeFactors hq1)
  have hsplit : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      (∏ q ∈ T.filter (fun q => q % 3 = 1), (1 + 1 / (q : ℚ))) *
        ∏ q ∈ T.filter (fun q => ¬ q % 3 = 1), (1 + 1 / (q : ℚ) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q % 3 = 1)]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, _⟩ := Finset.mem_filter.mp hq
      exact factor_le_one (hTmem q hqT).1.one_lt.le (fact_pos (hTmem q hqT).2.2.2)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, hq1⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _, hp3, hpf⟩ := hTmem q hqT
      have hq3 : q % 3 = 2 := by
        have : q % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      have he := hq2 q hpf hq3
      have he1 := fact_pos hpf
      exact factor_le_two hp.one_lt.le (by omega)
  have hcardT : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  obtain ⟨z, hzS, hz3, hz257⟩ := hz257
  have h5T2 : 5 ∈ T.filter (fun q => ¬ q % 3 = 1) := by
    obtain ⟨h5p, h52, h5sq⟩ := (hS 5).mp h5S
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h52, ?_⟩, by norm_num⟩
    exact Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩
  have hzT2 : z ∈ T.filter (fun q => ¬ q % 3 = 1) := by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2, ?_⟩, by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩
  have hc2ge : 2 ≤ (T.filter (fun q => ¬ q % 3 = 1)).card := by
    have hsub : ({5, z} : Finset ℕ) ⊆ T.filter (fun q => ¬ q % 3 = 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h5T2
      · rw [Finset.mem_singleton.mp hx']; exact hzT2
    calc 2 = ({5, z} : Finset ℕ).card := by rw [Finset.card_pair (by omega : 5 ≠ z)]
      _ ≤ (T.filter (fun q => ¬ q % 3 = 1)).card := Finset.card_le_card hsub
  have hc12 := Finset.card_filter_add_card_filter_not (s := T) (fun q => q % 3 = 1)
  have hk_le : (T.filter (fun q => q % 3 = 1)).card + 2 ≤ padicValNat 2 n := by omega
  have hT1 := list_bound 2000 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1) _ p1_2000_pairwise
    p1_2000_pos 0 (fun u hu _ hux => by
      have hodd : u % 2 = 1 := by
        rcases hu.1.eq_two_or_odd with e | e
        · omega
        · exact e
      have h6 : u % 6 = 1 := by omega
      have h7 : 7 ≤ u := by have := hu.1.two_le; omega
      have heq : 6 * (u / 6) + 1 = u := by omega
      rw [← heq]
      exact p1_2000_complete (u / 6) (by omega) (by
        rw [heq]; simp [h7, prime_sieve_3600 hu.1]))
    (T.filter (fun q => q % 3 = 1)) (fun t ht => by
      obtain ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
      exact ⟨⟨(hTmem t htT).1, ht1⟩, Nat.zero_le t⟩)
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  have h2f := two_factor_le ha125
  have hpos2000 : ∀ x ∈ [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999], 0 < x := fun x hx => (p1_2000_pos x hx).1
  have hT2mem : ∀ u ∈ T.filter (fun q => ¬ q % 3 = 1), u.Prime ∧ u % 6 = 5 := fun u hu => by
    obtain ⟨huT, hu1⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp, hp2, hp3, _⟩ := hTmem u huT
    have hodd : u % 2 = 1 := by
      rcases hp.eq_two_or_odd with e | e
      · exact absurd e hp2
      · exact e
    have : u % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    exact ⟨hp, by omega⟩
  constructor
  · by_contra hlt
    have ha_le : padicValNat 2 n ≤ 128 := by omega
    have hk131 : (T.filter (fun q => q % 3 = 1)).card ≤ 131 := by omega
    rw [p1_2000_len, show (T.filter (fun q => q % 3 = 1)).card - 148 = 0 by omega,
      pow_zero, mul_one] at hT1
    have h1 := hT1.trans (take_mono _ hpos2000 hk131)
    have htake : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999].take 131 = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741] := rfl
    rw [htake] at h1
    have h1' := h1.trans prod_p1_131
    have h2' := c2_all_bound (T.filter (fun q => ¬ q % 3 = 1)) hT2mem
    have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
        (188783 / 100000 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764)) :=
      hsplit.trans (mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have hT0 : (0 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul := mul_le_mul h2f hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul
  · intro h11
    by_contra hlt
    have ha_le : padicValNat 2 n ≤ 144 := by omega
    have hk146 : (T.filter (fun q => q % 3 = 1)).card ≤ 146 := by omega
    rw [p1_2000_len, show (T.filter (fun q => q % 3 = 1)).card - 148 = 0 by omega,
      pow_zero, mul_one] at hT1
    have h1 := hT1.trans (take_mono _ hpos2000 hk146)
    have htake : [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999].take 146 = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987] := rfl
    rw [htake] at h1
    have h1' := h1.trans prod_p1_146
    have h2' := c2_no11_bound (T.filter (fun q => ¬ q % 3 = 1)) (fun u hu => by
      obtain ⟨hp, h6⟩ := hT2mem u hu
      have hne11 : u ≠ 11 := by
        rintro rfl
        exact h11 (Nat.dvd_of_mem_primeFactors (hTmem 11 (Finset.mem_filter.mp hu).1).2.2.2)
      exact ⟨hp, h6, hne11⟩)
    have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
        (9516539 / 5000000 : ℚ) * ((10498267 / 10000000 : ℚ) * (1765 / 1764)) :=
      hsplit.trans (mul_le_mul h1' h2' (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have hT0 : (0 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hmul := mul_le_mul h2f hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul

theorem bound_no5 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n) (h5n : ¬ 5 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) (hz : ∃ z ∈ S, z % 3 = 2) :
    608 ≤ padicValNat 2 n := by
  have hn : n ≠ 0 := h.2.ne'
  set T := n.primeFactors.erase 2
  have hTmem : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∈ n.primeFactors := by
    intro q hq
    have hq1 := Finset.mem_of_mem_erase hq
    refine ⟨Nat.prime_of_mem_primeFactors hq1, Finset.ne_of_mem_erase hq, ?_, ?_, hq1⟩
    · rintro rfl; exact h3n (Nat.dvd_of_mem_primeFactors hq1)
    · rintro rfl; exact h5n (Nat.dvd_of_mem_primeFactors hq1)
  have hsplit : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      (∏ q ∈ T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4), (1 + 1 / (q : ℚ))) *
        ∏ q ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q % 5 ≠ 4)), (1 + 1 / (q : ℚ) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, _⟩ := Finset.mem_filter.mp hq
      exact factor_le_one (hTmem q hqT).1.one_lt.le (fact_pos (hTmem q hqT).2.2.2.2)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, hnot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _, hp3, _, hpf⟩ := hTmem q hqT
      have he1 := fact_pos hpf
      have he2 : 2 ≤ n.factorization q := by
        by_cases h1 : q % 3 = 1
        · have h54 : q % 5 = 4 := by
            by_contra hne
            exact hnot ⟨h1, hne⟩
          have hne1 : n.factorization q ≠ 1 := fun heq => no5_simple_mod5 h h5n hpf heq h54
          omega
        · have hq3 : q % 3 = 2 := by
            have : q % 3 ≠ 0 := fun h0 =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            omega
          have := hq2 q hpf hq3
          omega
      exact factor_le_two hp.one_lt.le he2
  have hcardT : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  obtain ⟨z, hzS, hz3⟩ := hz
  have hzT2 : z ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q % 5 ≠ 4)) := by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2, ?_⟩, fun h1 => by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩
  have hc12 := Finset.card_filter_add_card_filter_not (s := T) (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)
  have hc2pos : 0 < (T.filter (fun q => ¬ (q % 3 = 1 ∧ q % 5 ≠ 4))).card :=
    Finset.card_pos.mpr ⟨z, hzT2⟩
  have hT1 := list_bound 3600 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1 ∧ u % 5 ≠ 4) _
    p1_no5_pairwise p1_no5_pos 0 (fun u hu _ hux => by
      have hodd : u % 2 = 1 := by
        rcases hu.1.eq_two_or_odd with e | e
        · omega
        · exact e
      have h6 : u % 6 = 1 := by omega
      have h7 : 7 ≤ u := by have := hu.1.two_le; omega
      have heq : 6 * (u / 6) + 1 = u := by omega
      rw [← heq]
      exact p1_no5_complete (u / 6) (by omega) (by
        rw [heq]
        have h54 : (u % 5 != 4) = true := bne_iff_ne.mpr hu.2.2
        simp [h7, h54, prime_sieve_3600 hu.1]))
    (T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)) (fun t ht => by
      obtain ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
      exact ⟨⟨(hTmem t htT).1, ht1⟩, Nat.zero_le t⟩)
  have hT2 : ∏ q ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q % 5 ≠ 4)), (1 + 1 / (q : ℚ) ^ 2) ≤
      (10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100)) := by
    apply c2_no5_bound
    intro u hu
    obtain ⟨huT, hnot⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp, hp2, hp3, hp5, _⟩ := hTmem u huT
    have hodd : u % 2 = 1 := by
      rcases hp.eq_two_or_odd with e | e
      · exact absurd e hp2
      · exact e
    have h3ne : u % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    refine ⟨hp, hp5, ?_⟩
    by_cases h1 : u % 3 = 1
    · have h54 : u % 5 = 4 := by by_contra hne; exact hnot ⟨h1, hne⟩
      exact Or.inr (by omega)
    · exact Or.inl (by omega)
  by_contra hlt
  have ha_le : padicValNat 2 n ≤ 600 := by omega
  have hk_le : (T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card ≤ 599 := by omega
  have hpos : ∀ x ∈ [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583], 0 < x := fun x hx => (p1_no5_pos x hx).1
  have htake_le : (([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take (T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card).map
      (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2162927 / 1250000 := by
    have hmono := take_mono [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] hpos (show (T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card ≤ 599 by omega)
    have htake : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take 599 = [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] :=
      List.take_of_length_le (by rw [p1_no5_len]; norm_num)
    rw [htake] at hmono
    exact hmono.trans prod_p1_no5
  have hexp_le : (1 + 1 / (3600 : ℚ)) ^ ((T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card - [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].length) ≤
      (3600 : ℚ) / (3600 - 412) := by
    rw [p1_no5_len]
    have hsub_le : (T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card - 187 ≤ 412 := by omega
    have h1 : (1 + 1 / (3600 : ℚ)) ^ ((T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4)).card - 187) ≤
        (1 + 1 / (3600 : ℚ)) ^ 412 :=
      pow_le_pow_right₀ (by norm_num) hsub_le
    exact h1.trans (by
      simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 412 (by norm_num))
  have hT1' : ∏ q ∈ T.filter (fun q => q % 3 = 1 ∧ q % 5 ≠ 4), (1 + 1 / (q : ℚ)) ≤
      (2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 412)) :=
    hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
  have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 412))) *
      ((10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100))) :=
    hsplit.trans (mul_le_mul hT1' hT2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  have hT0 : (0 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
  rw [hW] at hmul
  norm_num at hmul

theorem bound_not7simp {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) (h5S : 5 ∈ S) (h7ne : n.factorization 7 ≠ 1)
    (hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z) :
    488 ≤ padicValNat 2 n := by
  have hn : n ≠ 0 := h.2.ne'
  set T := n.primeFactors.erase 2
  have hTmem : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∈ n.primeFactors := by
    intro q hq
    have hq1 := Finset.mem_of_mem_erase hq
    refine ⟨Nat.prime_of_mem_primeFactors hq1, Finset.ne_of_mem_erase hq, ?_, hq1⟩
    rintro rfl
    exact h3n (Nat.dvd_of_mem_primeFactors hq1)
  have hsplit : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      (∏ q ∈ T.filter (fun q => q % 3 = 1 ∧ q ≠ 7), (1 + 1 / (q : ℚ))) *
        ∏ q ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7)), (1 + 1 / (q : ℚ) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun q => q % 3 = 1 ∧ q ≠ 7)]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, _⟩ := Finset.mem_filter.mp hq
      exact factor_le_one (hTmem q hqT).1.one_lt.le (fact_pos (hTmem q hqT).2.2.2)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro q hq
      obtain ⟨hqT, hnot⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _, hp3, hpf⟩ := hTmem q hqT
      have he1 := fact_pos hpf
      have he2 : 2 ≤ n.factorization q := by
        by_cases h7 : q = 7
        · subst h7; omega
        · have hq3 : q % 3 = 2 := by
            have : q % 3 ≠ 0 := fun h0 =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            have : q % 3 ≠ 1 := fun h1 => hnot ⟨h1, h7⟩
            omega
          have := hq2 q hpf hq3
          omega
      exact factor_le_two hp.one_lt.le he2
  have hcardT : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  obtain ⟨z, hzS, hz3, hz257⟩ := hz257
  have h5T2 : 5 ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7)) := by
    obtain ⟨h5p, h52, h5sq⟩ := (hS 5).mp h5S
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h52, ?_⟩, by norm_num⟩
    exact Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩
  have hzT2 : z ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7)) := by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz2, ?_⟩, fun h1 => by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩
  have hc2ge : 2 ≤ (T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7))).card := by
    have hsub : ({5, z} : Finset ℕ) ⊆ T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7)) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h5T2
      · rw [Finset.mem_singleton.mp hx']; exact hzT2
    calc 2 = ({5, z} : Finset ℕ).card := by rw [Finset.card_pair (by omega : 5 ≠ z)]
      _ ≤ (T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7))).card := Finset.card_le_card hsub
  have hc12 := Finset.card_filter_add_card_filter_not (s := T) (fun q => q % 3 = 1 ∧ q ≠ 7)
  have hT1 := list_bound 3600 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1 ∧ u ≠ 7) _
    p1_no7_pairwise p1_no7_pos 0 (fun u hu _ hux => by
      have hodd : u % 2 = 1 := by
        rcases hu.1.eq_two_or_odd with e | e
        · omega
        · exact e
      have h6 : u % 6 = 1 := by omega
      have h13 : 13 ≤ u := by have := hu.1.two_le; have := hu.2.2; omega
      have heq : 6 * (u / 6) + 1 = u := by omega
      rw [← heq]
      exact p1_no7_complete (u / 6) (by omega) (by
        rw [heq]; simp [h13, prime_sieve_3600 hu.1]))
    (T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)) (fun t ht => by
      obtain ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
      exact ⟨⟨(hTmem t htT).1, ht1⟩, Nat.zero_le t⟩)
  have hT2 : ∏ q ∈ T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7)), (1 + 1 / (q : ℚ) ^ 2) ≤
      ((10585029 / 10000000 : ℚ) * (1765 / 1764)) * (50 / 49) := by
    set V := T.filter (fun q => ¬ (q % 3 = 1 ∧ q ≠ 7))
    rw [← Finset.prod_filter_mul_prod_filter_not V (fun q => q ≠ 7)]
    have hv1 : ∏ q ∈ V.filter (fun q => q ≠ 7), (1 + 1 / (q : ℚ) ^ 2) ≤
        (10585029 / 10000000 : ℚ) * (1765 / 1764) := by
      apply c2_all_bound
      intro u hu
      obtain ⟨huV, hne7⟩ := Finset.mem_filter.mp hu
      obtain ⟨huT, hnot⟩ := Finset.mem_filter.mp huV
      obtain ⟨hp, hp2, hp3, _⟩ := hTmem u huT
      have hodd : u % 2 = 1 := by
        rcases hp.eq_two_or_odd with e | e
        · exact absurd e hp2
        · exact e
      have h3ne : u % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have h3ne1 : u % 3 ≠ 1 := fun h1 => hnot ⟨h1, hne7⟩
      exact ⟨hp, by omega⟩
    have hv2 : ∏ q ∈ V.filter (fun q => ¬ q ≠ 7), (1 + 1 / (q : ℚ) ^ 2) ≤ 50 / 49 := by
      have hsub : V.filter (fun q => ¬ q ≠ 7) ⊆ {7} := fun x hx => by
        obtain ⟨_, h7⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_singleton.mpr (by omega)
      calc ∏ q ∈ V.filter (fun q => ¬ q ≠ 7), (1 + 1 / (q : ℚ) ^ 2)
          ≤ ∏ q ∈ ({7} : Finset ℕ), (1 + 1 / (q : ℚ) ^ 2) :=
            prod_le_of_subset_rat (fun q : ℕ => 1 + 1 / (q : ℚ) ^ 2) hsub
              (fun q _ => le_add_of_nonneg_right (by positivity))
        _ = 50 / 49 := by norm_num
    exact mul_le_mul hv1 hv2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  by_contra hlt
  have ha_le : padicValNat 2 n ≤ 480 := by omega
  have hk_le : (T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card ≤ 478 := by omega
  have hpos : ∀ x ∈ [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583], 0 < x := fun x hx => (p1_no7_pos x hx).1
  have htake_le : (([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take (T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card).map
      (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8643207 / 5000000 := by
    have hmono := take_mono [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] hpos (show (T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card ≤ 478 by omega)
    have htake : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take 478 = [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] :=
      List.take_of_length_le (by rw [p1_no7_len]; norm_num)
    rw [htake] at hmono
    exact hmono.trans prod_p1_no7
  have hexp_le : (1 + 1 / (3600 : ℚ)) ^ ((T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card - [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].length) ≤
      (3600 : ℚ) / (3600 - 232) := by
    rw [p1_no7_len]
    have hsub_le : (T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card - 246 ≤ 232 := by omega
    have h1 : (1 + 1 / (3600 : ℚ)) ^ ((T.filter (fun q => q % 3 = 1 ∧ q ≠ 7)).card - 246) ≤
        (1 + 1 / (3600 : ℚ)) ^ 232 :=
      pow_le_pow_right₀ (by norm_num) hsub_le
    exact h1.trans (by
      simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 232 (by norm_num))
  have hT1' : ∏ q ∈ T.filter (fun q => q % 3 = 1 ∧ q ≠ 7), (1 + 1 / (q : ℚ)) ≤
      (8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 232)) :=
    hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
  have hprod : ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) ≤
      ((8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 232))) *
      (((10585029 / 10000000 : ℚ) * (1765 / 1764)) * (50 / 49)) :=
    hsplit.trans (mul_le_mul hT1' hT2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  have hT0 : (0 : ℚ) ≤ ∏ q ∈ T, (1 + 1 / (q : ℚ) ^ n.factorization q) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
  rw [hW] at hmul
  norm_num at hmul

-- Section 8. The reduction.

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨A1 + A2 + A3, fun n h S hS hc hna h3n _ ha125 hsimp hq2 hz hcard hsrc ha8 h257 h65537 => ?_⟩
  have hord : ∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n →
      ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → 2 ^ (t + 2) ∣ q - 1 :=
    fun t ht hda q hqp hd => two_pow_add_two_dvd_pred ht (by omega) hda hqp hd
  have hsrc2 := exists_odd_val_second_source h hS hq2 ha8 (by omega)
  obtain ⟨hf64, hf128⟩ := fermat_32_64 h hS hq2
  obtain ⟨hp257, hp65537, hp641⟩ := component_propagation h hS hq2
  by_cases h5n : 5 ∣ n
  · have h5S : 5 ∈ S := mem_S_of_mod3_eq_two h hS hq2 (by norm_num) (by norm_num) (by norm_num) h5n
    have h5prod := five_sq_dvd_other_components h hS ha8 h5S
    have hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z := by
      obtain ⟨z, hzS, hz3, hz257, _⟩ := hsrc2
      exact ⟨z, hzS, hz3, hz257⟩
    by_cases h7 : n.factorization 7 = 1
    · obtain ⟨h136, h152⟩ := bound_5S h hS h3n ha8 ha125 hq2 hcard h5S hz257
      have := h1 n h S hS hc hna h3n ha8 h136 h152 hsimp hq2 hcard hsrc hord hsrc2
        h257 h65537 hf64 hf128 hp257 hp65537 hp641 h5S h7 h5prod
      omega
    · have h488 := bound_not7simp h hS h3n ha8 ha125 hq2 hcard h5S h7 hz257
      have := h3 n h S hS hc hna h3n ha8 h488 hsimp hq2 hcard hsrc hord hsrc2
        h257 h65537 hf64 hf128 hp257 hp65537 hp641 h5S h7 h5prod
      omega
  · have h608 := bound_no5 h hS h3n h5n ha8 ha125 hq2 hcard (by
      obtain ⟨z, hzS, hz3, _⟩ := hz; exact ⟨z, hzS, hz3⟩)
    have hsimp5 : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4 :=
      fun p hp hp2 he1 => ⟨hsimp p hp hp2 he1, no5_simple_mod5 h h5n hp he1⟩
    have hrep4 : ∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 = 0 :=
      fun q hqS hq3 hq5 => no5_rep_mod4 h hS hq2 h5n hqS hq3 hq5
    have hp257' : 257 ∈ S → n.factorization 257 % 4 = 0 ∧
        (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
        (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
        (n.factorization 257 % 32 = 16 → 25409 ∈ S) := fun h257S =>
      ⟨hrep4 257 h257S (by norm_num) (Or.inl (by norm_num)),
       (hp257 h257S).2.1, (hp257 h257S).2.2.1, (hp257 h257S).2.2.2⟩
    have hp65537' : 65537 ∈ S → n.factorization 65537 % 4 = 0 ∧
        (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
        (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S) := fun h65S =>
      ⟨hrep4 65537 h65S (by norm_num) (Or.inl (by norm_num)),
       (hp65537 h65S).2.1, (hp65537 h65S).2.2⟩
    have := h2 n h S hS hc hna h3n h5n ha8 h608 hsimp5 hq2 hrep4 hcard hsrc hord hsrc2
      h257 h65537 hf64 hf128 hp257' hp65537' hp641
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
