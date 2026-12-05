import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R2
-- Credit: @agentcarlosian
-- Kills nine Fermat levels (F8..F13, F15, F17, F19) unconditionally via the stripped
-- exponent-11 unitary balance equation and Lucas-certified prime chains hitting the
-- stripped primes {7, 17, 67, 83} or forcing 5^2 | LHS. This upgrades 256 | a to
-- either a % 32768 = 16384 (H1, F14 level) or 65536 | a with F17 and F19 excluded (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    padicValNat 2 n % 32768 = 16384 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    65536 ∣ padicValNat 2 n →
    padicValNat 2 n % 262144 ≠ 131072 →
    padicValNat 2 n % 1048576 ≠ 524288 →
    padicValNat 2 n ≤ A

lemma fermat_dvd_of_residue {p k : ℕ}
    (h : (2 : ZMod p) ^ (2 ^ k : ℕ) = -1) :
    p ∣ 2 ^ (2 ^ k) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h, neg_add_cancel]

lemma prime_dvd_pow_eq {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hd : q ∣ p ^ e) :
    q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)

-- Lucas primality certificates for Fermat factors and chain primes

lemma prime_114689 : Nat.Prime 114689 := by
  apply lucas_primality 114689 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 14 * 7 at hd
  have hcases : q = 2 ∨ q = 7 := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
  rcases hcases with rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_974849 : Nat.Prime 974849 := by
  apply lucas_primality 974849 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 13 * 7 * 17 at hd
  have hcases : q = 2 ∨ q = 7 ∨ q = 17 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_primality 2424833 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 16 * 37 at hd
  have hcases : q = 2 ∨ q = 37 := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
  rcases hcases with rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_63766529 : Nat.Prime 63766529 := by
  apply lucas_primality 63766529 13 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 16 * 7 * 139 at hd
  have hcases : q = 2 ∨ q = 7 ∨ q = 139 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas_primality 1214251009 7 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 21 * 3 * 193 at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 193 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas_primality 6487031809 7 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 14 * 3 ^ 2 * 29 * 37 * 41 at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 37 ∨ q = 41 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
          · exact Or.inr (Or.inl (prime_dvd_pow_eq hq Nat.prime_three h))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_70525124609 : Nat.Prime 70525124609 := by
  apply lucas_primality 70525124609 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 21 * 33629 at hd
  have hcases : q = 2 ∨ q = 33629 := by
    rcases hq.dvd_mul.mp hd with h | h
    · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)
  rcases hcases with rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_2821517 : Nat.Prime 2821517 := by
  apply lucas_primality 2821517 2 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 2 * 449 * 1571 at hd
  have hcases : q = 2 ∨ q = 449 ∨ q = 1571 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply lucas_primality 31065037602817 5 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 19 * 3 * 7 * 2821517 at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 2821517 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_2821517).mp h)))
  rcases hcases with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_1001017 : Nat.Prime 1001017 := by
  apply lucas_primality 1001017 7 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 3 * 3 ^ 2 * 13903 at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 13903 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl (prime_dvd_pow_eq hq Nat.prime_three h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_1069660739759 : Nat.Prime 1069660739759 := by
  apply lucas_primality 1069660739759 17 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 * 13 * 73 * 563 * 1001017 at hd
  have hcases : q = 2 ∨ q = 13 ∨ q = 73 ∨ q = 563 ∨ q = 1001017 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
        · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_1001017).mp h))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  apply lucas_primality 2663848877152141313 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 17 * 19 * 1069660739759 at hd
  have hcases : q = 2 ∨ q = 19 ∨ q = 1069660739759 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_1069660739759).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_611065913 : Nat.Prime 611065913 := by
  apply lucas_primality 611065913 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 3 * 1013 * 75403 at hd
  have hcases : q = 2 ∨ q = 1013 ∨ q = 75403 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_206487726925483 : Nat.Prime 206487726925483 := by
  apply lucas_primality 206487726925483 2 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 * 3 ^ 2 * 18773 * 611065913 at hd
  have hcases : q = 2 ∨ q = 3 ∨ q = 18773 ∨ q = 611065913 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        · exact Or.inr (Or.inl (prime_dvd_pow_eq hq Nat.prime_three h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_611065913).mp h)))
  rcases hcases with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_primality 3853149761 6 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 6 * 5 * 719 * 16747 at hd
  have hcases : q = 2 ∨ q = 5 ∨ q = 719 ∨ q = 16747 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h)))
  rcases hcases with rfl | rfl | rfl | rfl <;> (reduce_mod_char; decide)

lemma prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_primality 1238926361552897 3 (by reduce_mod_char)
  intro q hq hd
  change q ∣ 2 ^ 11 * 157 * 3853149761 at hd
  have hcases : q = 2 ∨ q = 157 ∨ q = 3853149761 := by
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h1 | h1
      · exact Or.inl (prime_dvd_pow_eq hq Nat.prime_two h1)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp h))
  rcases hcases with rfl | rfl | rfl <;> (reduce_mod_char; decide)

-- Stripped balance propagation lemmas

lemma stripped_mem_of_dvd_lhs {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (hbal : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1)) : r ∈ Q := by
  rw [hbal] at hd
  have hnot2 : ¬ r ∣ 2 ^ (a + 1) := fun h => hr2 (prime_dvd_pow_eq hr Nat.prime_two h)
  have hnot3 : ¬ r ∣ 6561 := by
    intro h
    have h' : r ∣ 3 ^ 8 := by simpa using h
    exact hr3 (prime_dvd_pow_eq hr Nat.prime_three h')
  have hprod : r ∣ ∏ p ∈ Q, p := by
    rcases hr.dvd_mul.mp hd with h12 | h3
    · rcases hr.dvd_mul.mp h12 with h1 | h2
      · exact False.elim (hnot2 h1)
      · exact False.elim (hnot3 h2)
    · exact h3
  obtain ⟨p, hpQ, hrp⟩ := (hr.prime.dvd_finsetProd_iff _).mp hprod
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hQ p hpQ)).mp hrp]

lemma stripped_seed {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (hbal : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ 2 ^ a + 1) : r ∈ Q :=
  stripped_mem_of_dvd_lhs hQ hbal hr hr2 hr3
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd 8192) _)

lemma stripped_advance {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (hbal : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    {p r : ℕ} (hp : p ∈ Q) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hd : r ∣ p + 1) :
    r ∈ Q :=
  stripped_mem_of_dvd_lhs hQ hbal hr hr2 hr3
    (dvd_mul_of_dvd_right (dvd_trans hd (Finset.dvd_prod_of_mem (fun x => x + 1) hp)) _)

lemma stripped_no_double_five {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (hbal : (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 6561 * ∏ p ∈ Q, p)
    {p1 p2 : ℕ} (hp1 : p1 ∈ Q) (hp2 : p2 ∈ Q) (hne : p1 ≠ p2)
    (h51 : 5 ∣ p1 + 1) (h52 : 5 ∣ p2 + 1) : False := by
  have h5p : Nat.Prime 5 := by norm_num
  have hpair : (p1 + 1) * (p2 + 1) ∣ ∏ p ∈ Q, (p + 1) := by
    rw [← Finset.mul_prod_erase Q (fun x => x + 1) hp1]
    have hp2' : p2 ∈ Q.erase p1 := Finset.mem_erase.mpr ⟨hne.symm, hp2⟩
    rw [← Finset.mul_prod_erase (Q.erase p1) (fun x => x + 1) hp2']
    exact ⟨∏ p ∈ (Q.erase p1).erase p2, (p + 1), by ring⟩
  have h25lhs : 5 * 5 ∣ (2 ^ a + 1) * 8192 * ∏ p ∈ Q, (p + 1) :=
    dvd_mul_of_dvd_right (dvd_trans (mul_dvd_mul h51 h52) hpair) _
  rw [hbal] at h25lhs
  have hcop : Nat.Coprime (5 * 5) (2 ^ (a + 1) * 6561) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · exact Nat.Coprime.pow_right _ (by decide)
    · decide
  have h25prod : 5 * 5 ∣ ∏ p ∈ Q, p := hcop.dvd_of_dvd_mul_left h25lhs
  have h5Q : 5 ∈ Q := by
    have h5prod : 5 ∣ ∏ p ∈ Q, p := dvd_trans ⟨5, rfl⟩ h25prod
    obtain ⟨p, hpQ, h5p'⟩ := (h5p.prime.dvd_finsetProd_iff _).mp h5prod
    rwa [(Nat.prime_dvd_prime_iff_eq h5p (hQ p hpQ)).mp h5p']
  rw [← Finset.mul_prod_erase Q (fun x => x) h5Q] at h25prod
  have h5erase : 5 ∣ ∏ p ∈ Q.erase 5, p := (mul_dvd_mul_iff_left (by decide : 5 ≠ 0)).mp h25prod
  obtain ⟨p, hpE, h5p'⟩ := (h5p.prime.dvd_finsetProd_iff _).mp h5erase
  have hp5 : 5 = p := (Nat.prime_dvd_prime_iff_eq h5p (hQ p (Finset.mem_of_mem_erase hpE))).mp h5p'
  exact (Finset.mem_erase.mp hpE).1 hp5.symm

-- Fermat factor divisibilities

lemma dvd_F8 : 1238926361552897 ∣ 2 ^ (2 ^ 8) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F9 : 2424833 ∣ 2 ^ (2 ^ 9) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F10 : 6487031809 ∣ 2 ^ (2 ^ 10) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F11 : 974849 ∣ 2 ^ (2 ^ 11) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F12a : 114689 ∣ 2 ^ (2 ^ 12) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F12b : 63766529 ∣ 2 ^ (2 ^ 12) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F13 : 2663848877152141313 ∣ 2 ^ (2 ^ 13) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F15 : 1214251009 ∣ 2 ^ (2 ^ 15) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F17 : 31065037602817 ∣ 2 ^ (2 ^ 17) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma dvd_F19 : 70525124609 ∣ 2 ^ (2 ^ 19) + 1 :=
  fermat_dvd_of_residue (by reduce_mod_char)

lemma fermat_to_pow_add_one {a k p : ℕ}
    (hres : a % (2 * 2 ^ k) = 2 ^ k) (hfp : p ∣ 2 ^ (2 ^ k) + 1) :
    p ∣ 2 ^ a + 1 := by
  have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2 ^ k) hres
  rw [Nat.add_comm 1, Nat.add_comm 1] at hd
  exact dvd_trans hfp hd

lemma step_double {a d : ℕ} (h1 : d ∣ a) (h2 : a % (2 * d) ≠ d) : 2 * d ∣ a := by
  obtain ⟨k, rfl⟩ := h1
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m, by ring⟩
  · exfalso
    apply h2
    have hmod : d * (2 * m + 1) = 2 * d * m + d := by ring
    rw [hmod, Nat.mul_add_mod]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact Nat.mod_eq_of_lt (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hperfect unique he old1 old2 old3 hfive lower sieve h128 h256
  let a := padicValNat 2 n
  have hn0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hperfect h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨advance, seed, _, _, _, _, from3, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) (by decide : Nat.Prime 3)) E
  have fixed := E1052Strip.forced_fixed advance from3
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7, 17, 67, 83, 331, 661}
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1
  have h7Q : 7 ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have h17Q : 17 ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have h67Q : 67 ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have h83Q : 83 ∉ Q := fun h => (Finset.mem_sdiff.mp h).2 (by decide)
  have hno8 : a % 512 ≠ 256 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_1238926361552897 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 8) (by simpa [a] using hres) dvd_F8)
    have hp2 := stripped_advance hQ stripped hp1 prime_206487726925483 (by decide) (by decide)
      (by decide)
    have hp3 := stripped_advance hQ stripped hp2 (by norm_num) (by decide) (by decide)
      (by decide : 11621 ∣ 206487726925483 + 1)
    have hp4 := stripped_advance hQ stripped hp3 (by norm_num) (by decide) (by decide)
      (by decide : 13 ∣ 11621 + 1)
    exact h7Q (stripped_advance hQ stripped hp4 (by norm_num) (by decide) (by decide)
      (by decide : 7 ∣ 13 + 1))
  have hno9 : a % 1024 ≠ 512 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_2424833 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 9) (by simpa [a] using hres) dvd_F9)
    have hp2 := stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 1259 ∣ 2424833 + 1)
    exact h7Q (stripped_advance hQ stripped hp2 (by norm_num) (by decide) (by decide)
      (by decide : 7 ∣ 1259 + 1))
  have hno10 : a % 2048 ≠ 1024 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_6487031809 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 10) (by simpa [a] using hres) dvd_F10)
    exact h7Q (stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 7 ∣ 6487031809 + 1))
  have hno11 : a % 4096 ≠ 2048 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_974849 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 11) (by simpa [a] using hres) dvd_F11)
    exact h67Q (stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 67 ∣ 974849 + 1))
  have hno12 : a % 8192 ≠ 4096 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_114689 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 12) (by simpa [a] using hres) dvd_F12a)
    have hp2 := stripped_seed hQ stripped prime_63766529 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 12) (by simpa [a] using hres) dvd_F12b)
    exact stripped_no_double_five hQ stripped hp1 hp2 (by decide)
      (by decide : 5 ∣ 114689 + 1) (by decide : 5 ∣ 63766529 + 1)
  have hno13 : a % 16384 ≠ 8192 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_2663848877152141313 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 13) (by simpa [a] using hres) dvd_F13)
    exact h83Q (stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 83 ∣ 2663848877152141313 + 1))
  have hno15 : a % 65536 ≠ 32768 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_1214251009 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 15) (by simpa [a] using hres) dvd_F15)
    exact h7Q (stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 7 ∣ 1214251009 + 1))
  have hno17 : a % 262144 ≠ 131072 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_31065037602817 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 17) (by simpa [a] using hres) dvd_F17)
    exact h67Q (stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 67 ∣ 31065037602817 + 1))
  have hno19 : a % 1048576 ≠ 524288 := by
    intro hres
    have hp1 := stripped_seed hQ stripped prime_70525124609 (by decide) (by decide)
      (fermat_to_pow_add_one (k := 19) (by simpa [a] using hres) dvd_F19)
    have hp2 := stripped_advance hQ stripped hp1 (by norm_num) (by decide) (by decide)
      (by decide : 3467 ∣ 70525124609 + 1)
    exact h17Q (stripped_advance hQ stripped hp2 (by norm_num) (by decide) (by decide)
      (by decide : 17 ∣ 3467 + 1))
  by_cases h14 : a % 32768 = 16384
  · exact (h1 n hperfect unique he old1 old2 old3 hfive lower sieve h14).trans (le_max_left _ _)
  · have h256d : 256 ∣ a := Nat.dvd_of_mod_eq_zero h256
    have h512d : 512 ∣ a := step_double (d := 256) h256d hno8
    have h1024d : 1024 ∣ a := step_double (d := 512) h512d hno9
    have h2048d : 2048 ∣ a := step_double (d := 1024) h1024d hno10
    have h4096d : 4096 ∣ a := step_double (d := 2048) h2048d hno11
    have h8192d : 8192 ∣ a := step_double (d := 4096) h4096d hno12
    have h16384d : 16384 ∣ a := step_double (d := 8192) h8192d hno13
    have h32768d : 32768 ∣ a := step_double (d := 16384) h16384d h14
    have h65536 : 65536 ∣ a := step_double (d := 32768) h32768d hno15
    exact (h2 n hperfect unique he old1 old2 old3 hfive lower sieve h65536 hno17 hno19).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R2
