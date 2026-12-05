import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-!
# A restriction on the exponent of 11 in a unitary perfect number

In this branch of Erdős problem 1052, let e be the exponent of 11 and a the
exponent of two. The parent assumes 64 divides e, 11 is the only repeated
odd prime, and a is 2 modulo 4. We prove that the exact power of two dividing
e has exponent 13 or at least 17. We also show 7 divides n whenever a is 2
modulo 4 in the repeated-eleven family, even without 64 dividing e.
This leaves two families in which to bound a, both with 7 as a forced divisor.

The unitary divisor product identity and the unique-source lemmas are from
the upstream reductions imported here. The collision at three also occurs
in PR #46528 for the preceding ranges. The factors of 11^(2^t)+1 can be
looked up in FactorDB, for example https://factordb.com/index.php?id=1000000000017210397 .
The local Lucas certificates and divisibility checks establish each factor used below.
The proof forcing 7 also uses the upstream master_gen, mersenne_bound, and
zleaves_one inequalities for the chains of prime divisors of p+1.

Problem: https://www.erdosproblems.com/1052
Credit: @NoahThatsWack
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Bound a when the exponent of 11 is an odd multiple of 8192. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    7 ∣ n → n.factorization 11 % 16384 = 8192 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n ≤ B

/-- Bound a when the exponent of 11 is a multiple of 131072. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    7 ∣ n → 131072 ∣ n.factorization 11 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n ≤ B

/-- Factor a prime divisor through a positive power. -/
theorem primeDvdPow {p q k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) : p ∣ q ^ k ↔ p ∣ q :=
  ⟨hp.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self q hk)⟩

private theorem primeCert_2 : Nat.Prime 2 := by norm_num

private theorem primeCert_3 : Nat.Prime 3 := by norm_num

private theorem primeCert_19 : Nat.Prime 19 := by norm_num

private theorem primeCert_5 : Nat.Prime 5 := by norm_num

private theorem primeCert_523 : Nat.Prime 523 := by norm_num

private theorem primeCert_156901 : Nat.Prime 156901 := by
  apply lucas_primality 156901 (6 : ZMod 156901) (by reduce_mod_char)
  intro q hq h
  rw [show 156901 - 1 = 2^2 * 3 * 5^2 * 523 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5,
    Nat.prime_dvd_prime_iff_eq hq primeCert_523,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_29 : Nat.Prime 29 := by norm_num

private theorem primeCert_67 : Nat.Prime 67 := by norm_num

private theorem primeCert_46146251 : Nat.Prime 46146251 := by
  apply lucas_primality 46146251 (6 : ZMod 46146251) (by reduce_mod_char)
  intro q hq h
  rw [show 46146251 - 1 = 2 * 5^4 * 19 * 29 * 67 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (4:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5,
    Nat.prime_dvd_prime_iff_eq hq primeCert_19,
    Nat.prime_dvd_prime_iff_eq hq primeCert_29,
    Nat.prime_dvd_prime_iff_eq hq primeCert_67,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_316955440822738177 : Nat.Prime 316955440822738177 := by
  apply lucas_primality 316955440822738177 (5 : ZMod 316955440822738177) (by reduce_mod_char)
  intro q hq h
  rw [show 316955440822738177 - 1 = 2^8 * 3^2 * 19 * 156901 * 46146251 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    primeDvdPow hq (by decide : (8:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_19,
    Nat.prime_dvd_prime_iff_eq hq primeCert_156901,
    Nat.prime_dvd_prime_iff_eq hq primeCert_46146251,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_15361 : Nat.Prime 15361 := by norm_num

private theorem primeCert_7681 : Nat.Prime 7681 := by norm_num

private theorem primeCert_23 : Nat.Prime 23 := by norm_num

private theorem primeCert_29669 : Nat.Prime 29669 := by norm_num

private theorem primeCert_15190529 : Nat.Prime 15190529 := by
  apply lucas_primality 15190529 (3 : ZMod 15190529) (by reduce_mod_char)
  intro q hq h
  rw [show 15190529 - 1 = 2^9 * 29669 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (9:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_29669] at h
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_13 : Nat.Prime 13 := by norm_num

private theorem primeCert_17 : Nat.Prime 17 := by norm_num

private theorem primeCert_883 : Nat.Prime 883 := by norm_num

private theorem primeCert_30187 : Nat.Prime 30187 := by norm_num

private theorem primeCert_31 : Nat.Prime 31 := by norm_num

private theorem primeCert_25409 : Nat.Prime 25409 := by norm_num

private theorem primeCert_1171 : Nat.Prime 1171 := by norm_num

private theorem primeCert_51283 : Nat.Prime 51283 := by norm_num

private theorem primeCert_205133 : Nat.Prime 205133 := by
  apply lucas_primality 205133 (2 : ZMod 205133) (by reduce_mod_char)
  intro q hq h
  rw [show 205133 - 1 = 2^2 * 51283 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_51283] at h
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_7686743777 : Nat.Prime 7686743777 := by
  apply lucas_primality 7686743777 (3 : ZMod 7686743777) (by reduce_mod_char)
  intro q hq h
  rw [show 7686743777 - 1 = 2^5 * 1171 * 205133 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (5:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_1171,
    Nat.prime_dvd_prime_iff_eq hq primeCert_205133,
    or_assoc] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_24218746606094333 : Nat.Prime 24218746606094333 := by
  apply lucas_primality 24218746606094333 (2 : ZMod 24218746606094333) (by reduce_mod_char)
  intro q hq h
  rw [show 24218746606094333 - 1 = 2^2 * 31 * 25409 * 7686743777 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_31,
    Nat.prime_dvd_prime_iff_eq hq primeCert_25409,
    Nat.prime_dvd_prime_iff_eq hq primeCert_7686743777,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_7 : Nat.Prime 7 := by norm_num

private theorem primeCert_311 : Nat.Prime 311 := by norm_num

private theorem primeCert_41 : Nat.Prime 41 := by norm_num

private theorem primeCert_59 : Nat.Prime 59 := by norm_num

private theorem primeCert_103 : Nat.Prime 103 := by norm_num

private theorem primeCert_158003 : Nat.Prime 158003 := by
  apply lucas_primality 158003 (2 : ZMod 158003) (by reduce_mod_char)
  intro q hq h
  rw [show 158003 - 1 = 2 * 13 * 59 * 103 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_13,
    Nat.prime_dvd_prime_iff_eq hq primeCert_59,
    Nat.prime_dvd_prime_iff_eq hq primeCert_103,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_38639 : Nat.Prime 38639 := by norm_num

private theorem primeCert_459565845280093 : Nat.Prime 459565845280093 := by
  apply lucas_primality 459565845280093 (2 : ZMod 459565845280093) (by reduce_mod_char)
  intro q hq h
  rw [show 459565845280093 - 1 = 2^2 * 3^3 * 17 * 41 * 158003 * 38639 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    primeDvdPow hq (by decide : (3:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_17,
    Nat.prime_dvd_prime_iff_eq hq primeCert_41,
    Nat.prime_dvd_prime_iff_eq hq primeCert_158003,
    Nat.prime_dvd_prime_iff_eq hq primeCert_38639,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_432205133115497383153 : Nat.Prime 432205133115497383153 := by
  apply lucas_primality 432205133115497383153 (5 : ZMod 432205133115497383153) (by reduce_mod_char)
  intro q hq h
  rw [show 432205133115497383153 - 1 = 2^4 * 3^3 * 7 * 311 * 459565845280093 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (3:ℕ) ≠ 0),
    primeDvdPow hq (by decide : (4:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_7,
    Nat.prime_dvd_prime_iff_eq hq primeCert_311,
    Nat.prime_dvd_prime_iff_eq hq primeCert_459565845280093,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_1578535964835518545627495431146947018052208210150401 : Nat.Prime 1578535964835518545627495431146947018052208210150401 := by
  apply lucas_primality 1578535964835518545627495431146947018052208210150401 (3 : ZMod 1578535964835518545627495431146947018052208210150401) (by reduce_mod_char)
  intro q hq h
  rw [show 1578535964835518545627495431146947018052208210150401 - 1 = 2^10 * 5^2 * 13 * 17 * 883 * 30187 * 24218746606094333 * 432205133115497383153 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    primeDvdPow hq (by decide : (10:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5,
    Nat.prime_dvd_prime_iff_eq hq primeCert_13,
    Nat.prime_dvd_prime_iff_eq hq primeCert_17,
    Nat.prime_dvd_prime_iff_eq hq primeCert_883,
    Nat.prime_dvd_prime_iff_eq hq primeCert_30187,
    Nat.prime_dvd_prime_iff_eq hq primeCert_24218746606094333,
    Nat.prime_dvd_prime_iff_eq hq primeCert_432205133115497383153,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_6229 : Nat.Prime 6229 := by norm_num

private theorem primeCert_1760464897 : Nat.Prime 1760464897 := by
  apply lucas_primality 1760464897 (5 : ZMod 1760464897) (by reduce_mod_char)
  intro q hq h
  rw [show 1760464897 - 1 = 2^12 * 3 * 23 * 6229 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (12:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_23,
    Nat.prime_dvd_prime_iff_eq hq primeCert_6229,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_880232449 : Nat.Prime 880232449 := by
  apply lucas_primality 880232449 (7 : ZMod 880232449) (by reduce_mod_char)
  intro q hq h
  rw [show 880232449 - 1 = 2^11 * 3 * 23 * 6229 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (11:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_23,
    Nat.prime_dvd_prime_iff_eq hq primeCert_6229,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_17203 : Nat.Prime 17203 := by norm_num

private theorem primeCert_1691123713 : Nat.Prime 1691123713 := by
  apply lucas_primality 1691123713 (7 : ZMod 1691123713) (by reduce_mod_char)
  intro q hq h
  rw [show 1691123713 - 1 = 2^15 * 3 * 17203 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (15:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_17203,
    or_assoc] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_39113 : Nat.Prime 39113 := by norm_num

private theorem primeCert_2190329 : Nat.Prime 2190329 := by
  apply lucas_primality 2190329 (6 : ZMod 2190329) (by reduce_mod_char)
  intro q hq h
  rw [show 2190329 - 1 = 2^3 * 7 * 39113 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (3:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_7,
    Nat.prime_dvd_prime_iff_eq hq primeCert_39113,
    or_assoc] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_11 : Nat.Prime 11 := by norm_num

private theorem primeCert_199 : Nat.Prime 199 := by norm_num

private theorem primeCert_269 : Nat.Prime 269 := by norm_num

private theorem primeCert_2971 : Nat.Prime 2971 := by norm_num

private theorem primeCert_592476821 : Nat.Prime 592476821 := by
  apply lucas_primality 592476821 (7 : ZMod 592476821) (by reduce_mod_char)
  intro q hq h
  rw [show 592476821 - 1 = 2^2 * 5 * 13^2 * 59 * 2971 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5,
    Nat.prime_dvd_prime_iff_eq hq primeCert_13,
    Nat.prime_dvd_prime_iff_eq hq primeCert_59,
    Nat.prime_dvd_prime_iff_eq hq primeCert_2971,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_1184953643 : Nat.Prime 1184953643 := by
  apply lucas_primality 1184953643 (2 : ZMod 1184953643) (by reduce_mod_char)
  intro q hq h
  rw [show 1184953643 - 1 = 2 * 592476821 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_592476821] at h
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_181688942081191 : Nat.Prime 181688942081191 := by
  apply lucas_primality 181688942081191 (3 : ZMod 181688942081191) (by reduce_mod_char)
  intro q hq h
  rw [show 181688942081191 - 1 = 2 * 3 * 5 * 19 * 269 * 1184953643 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5,
    Nat.prime_dvd_prime_iff_eq hq primeCert_19,
    Nat.prime_dvd_prime_iff_eq hq primeCert_269,
    Nat.prime_dvd_prime_iff_eq hq primeCert_1184953643,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_668960152470852980519 : Nat.Prime 668960152470852980519 := by
  apply lucas_primality 668960152470852980519 (11 : ZMod 668960152470852980519) (by reduce_mod_char)
  intro q hq h
  rw [show 668960152470852980519 - 1 = 2 * 11 * 29^2 * 199 * 181688942081191 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (2:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_11,
    Nat.prime_dvd_prime_iff_eq hq primeCert_29,
    Nat.prime_dvd_prime_iff_eq hq primeCert_199,
    Nat.prime_dvd_prime_iff_eq hq primeCert_181688942081191,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_72019615177179018262963851313153 : Nat.Prime 72019615177179018262963851313153 := by
  apply lucas_primality 72019615177179018262963851313153 (5 : ZMod 72019615177179018262963851313153) (by reduce_mod_char)
  intro q hq h
  rw [show 72019615177179018262963851313153 - 1 = 2^14 * 3 * 2190329 * 668960152470852980519 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (14:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_3,
    Nat.prime_dvd_prime_iff_eq hq primeCert_2190329,
    Nat.prime_dvd_prime_iff_eq hq primeCert_668960152470852980519,
    or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_167 : Nat.Prime 167 := by norm_num

private theorem primeCert_163841 : Nat.Prime 163841 := by
  apply lucas_primality 163841 (3 : ZMod 163841) (by reduce_mod_char)
  intro q hq h
  rw [show 163841 - 1 = 2^15 * 5 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (15:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_5] at h
  rcases h with rfl | rfl <;> reduce_mod_char <;> decide +kernel

private theorem primeCert_65537 : Nat.Prime 65537 := by norm_num

private theorem primeCert_59951 : Nat.Prime 59951 := by norm_num

private theorem primeCert_149300051969 : Nat.Prime 149300051969 := by
  apply lucas_primality 149300051969 (3 : ZMod 149300051969) (by reduce_mod_char)
  intro q hq h
  rw [show 149300051969 - 1 = 2^17 * 19 * 59951 by decide] at h
  simp only [Nat.Prime.dvd_mul hq,
    primeDvdPow hq (by decide : (17:ℕ) ≠ 0),
    Nat.prime_dvd_prime_iff_eq hq primeCert_2,
    Nat.prime_dvd_prime_iff_eq hq primeCert_19,
    Nat.prime_dvd_prime_iff_eq hq primeCert_59951,
    or_assoc] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

/-- If the odd multiples of d are excluded, a multiple of d is a multiple of 2*d. -/
theorem double_dvd_of_missing {d e : ℕ} (hd : d ∣ e) (h : e % (2 * d) ≠ d) : 2 * d ∣ e := by
  obtain ⟨k, rfl⟩ := hd
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero hk
    exact ⟨s, by rw [hs]; ring⟩
  · exact (h (by rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hk, Nat.mul_one])).elim

/-- A successor prime comes from p+1 for an odd prime p occurring just once.
Two simple primes contributing a factor 3 are impossible, as are two sources of 5. -/
theorem exponent_cases (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (h64 : 64 ∣ n.factorization 11) (ha : padicValNat 2 n % 4 = 2) :
    n.factorization 11 % 16384 = 8192 ∨ 131072 ∣ n.factorization 11 := by
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨h11, simple⟩ := simple_of_unique_repeated hn single
  have mem11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hn⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect mem11 (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨down, evenSource, unique, separate, _, _, fromEleven, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 11) (by norm_num : Nat.Prime 11)) balance
  have aMod : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have fiveSource := five_dvd_two_pow_add_one aMod
  have five : 5 ∈ P := evenSource 5 (by decide) (by decide) (by decide) fiveSource
  have closesThree (p : ℕ) (hp : p ∈ P) (hne : p ≠ 5) (h : 3 ∣ p+1) : False :=
    hne (unique 3 (by decide) (by decide) (by decide) p hp 5 five h (by decide))
  have closesFive (p : ℕ) (hp : p ∈ P) (h : 5 ∣ p+1) : False :=
    separate 5 (by decide) (by decide) (by decide) fiveSource p hp h
  have source (d p : ℕ) (prime : Nat.Prime p) (odd : p ≠ 2) (other : p ≠ 11)
      (factor : p ∣ 1 + 11 ^ d) (classOfE : n.factorization 11 % (2*d) = d) : p ∈ P :=
    fromEleven p prime odd (by simpa using other) (factor.trans (one_add_pow_dvd_of_odd_mul classOfE))
  have successor (p q : ℕ) (mem : p ∈ P) (prime : Nat.Prime q)
      (odd : q ≠ 2) (other : q ≠ 11) (factor : q ∣ p+1) : q ∈ P :=
    down q prime odd (by simpa using other) p mem factor
  have excluded64 : n.factorization 11 % 128 ≠ 64 := by
    intro residue
    have v0 := source 64 316955440822738177 primeCert_316955440822738177 (by decide) (by decide) (by decide +kernel) residue
    have v1 := successor 316955440822738177 251 v0 (by norm_num) (by decide) (by decide) (by decide)
    exact closesThree 251 v1 (by decide) (by decide)
  have h128 : 128 ∣ n.factorization 11 := double_dvd_of_missing h64 excluded64
  have excluded128 : n.factorization 11 % 256 ≠ 128 := by
    intro residue
    have v0 := source 128 15361 primeCert_15361 (by decide) (by decide) (by decide +kernel) residue
    have v1 := successor 15361 7681 v0 primeCert_7681 (by decide) (by decide) (by decide)
    have v2 := successor 7681 23 v1 primeCert_23 (by decide) (by decide) (by decide)
    exact closesThree 23 v2 (by decide) (by decide)
  have h256 : 256 ∣ n.factorization 11 := double_dvd_of_missing h128 excluded128
  have excluded256 : n.factorization 11 % 512 ≠ 256 := by
    intro residue
    have v0 := source 256 15190529 primeCert_15190529 (by decide) (by decide) (by decide +kernel) residue
    exact closesThree 15190529 v0 (by decide) (by decide)
  have h512 : 512 ∣ n.factorization 11 := double_dvd_of_missing h256 excluded256
  have excluded512 : n.factorization 11 % 1024 ≠ 512 := by
    intro residue
    have v0 := source 512 1578535964835518545627495431146947018052208210150401 primeCert_1578535964835518545627495431146947018052208210150401 (by decide) (by decide) (by decide +kernel) residue
    exact closesThree 1578535964835518545627495431146947018052208210150401 v0 (by decide) (by decide)
  have h1024 : 1024 ∣ n.factorization 11 := double_dvd_of_missing h512 excluded512
  have excluded1024 : n.factorization 11 % 2048 ≠ 1024 := by
    intro residue
    have v0 := source 1024 1760464897 primeCert_1760464897 (by decide) (by decide) (by decide +kernel) residue
    have v1 := successor 1760464897 880232449 v0 primeCert_880232449 (by decide) (by decide) (by decide)
    exact closesFive 880232449 v1 (by decide)
  have h2048 : 2048 ∣ n.factorization 11 := double_dvd_of_missing h1024 excluded1024
  have excluded2048 : n.factorization 11 % 4096 ≠ 2048 := by
    intro residue
    have v0 := source 2048 1691123713 primeCert_1691123713 (by decide) (by decide) (by decide +kernel) residue
    have v1 := successor 1691123713 23 v0 primeCert_23 (by decide) (by decide) (by decide)
    exact closesThree 23 v1 (by decide) (by decide)
  have h4096 : 4096 ∣ n.factorization 11 := double_dvd_of_missing h2048 excluded2048
  have excluded4096 : n.factorization 11 % 8192 ≠ 4096 := by
    intro residue
    have v0 := source 4096 72019615177179018262963851313153 primeCert_72019615177179018262963851313153 (by decide) (by decide) (by decide +kernel) residue
    have v1 := successor 72019615177179018262963851313153 167 v0 primeCert_167 (by decide) (by decide) (by decide)
    exact closesThree 167 v1 (by decide) (by decide)
  have h8192 : 8192 ∣ n.factorization 11 := double_dvd_of_missing h4096 excluded4096
  by_cases exceptional : n.factorization 11 % 16384 = 8192
  · exact Or.inl exceptional
  have h16384 : 16384 ∣ n.factorization 11 := double_dvd_of_missing h8192 exceptional
  have excluded16384 : n.factorization 11 % 32768 ≠ 16384 := by
    intro residue
    have v0 := source 16384 163841 primeCert_163841 (by decide) (by decide) (by decide +kernel) residue
    exact closesThree 163841 v0 (by decide) (by decide)
  have h32768 : 32768 ∣ n.factorization 11 := double_dvd_of_missing h16384 excluded16384
  have excluded32768 : n.factorization 11 % 65536 ≠ 32768 := by
    intro residue
    have v0 := source 32768 65537 primeCert_65537 (by decide) (by decide) (by decide +kernel) residue
    exact closesThree 65537 v0 (by decide) (by decide)
  have h65536 : 65536 ∣ n.factorization 11 := double_dvd_of_missing h32768 excluded32768
  have excluded65536 : n.factorization 11 % 131072 ≠ 65536 := by
    intro residue
    have v0 := source 65536 149300051969 primeCert_149300051969 (by decide) (by decide) (by decide +kernel) residue
    exact closesThree 149300051969 v0 (by decide) (by decide)
  have h131072 : 131072 ∣ n.factorization 11 := double_dvd_of_missing h65536 excluded65536
  exact Or.inr h131072

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 zleaves_one table_close kk_le)

/-- Without 7, even the full allowed product over chains of simple primes is too small. -/
theorem seven_mem {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 5 ≤ m) (he : 2 ≤ e) : 7 ∈ P := by
  classical
  by_contra h7
  obtain ⟨_, _, noFive, onlyFive⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  let β : ℕ → ℚ := fun p => if p = 3 then 8/5 else if p = 5 then 6/5 else if p = 7 then 1
    else ((p : ℚ)+1)/((p : ℚ)-1)
  have bd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · subst p
      norm_num [β]
    by_cases h5 : p = 5
    · subst p
      norm_num [β]
    have h7' : p ≠ 7 := fun h => h7 (h ▸ hp)
    simpa [β,h3,h5,h7'] using one_add_le_B (hP p hp).1.two_le
  obtain ⟨L,sub,leaf,master⟩ := master_gen hP (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 11))
    (by positivity) E β bd (fun p hp c hc hd _ neq => by
      by_cases h3 : c = 3
      · subst c
        have p5 := onlyFive p hp hd
        subst p
        norm_num [β]
      by_cases h5 : c = 5
      · subst c
        exact (noFive p hp hd).elim
      have h7' : c ≠ 7 := fun h => h7 (h ▸ hc)
      exact (neq (by simp [β,h3,h5,h7'])).elim)
  have leaf' : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c = 11 :=
    fun x hx c a b d => Finset.mem_singleton.mp (leaf x hx c a b d)
  have pos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (bd x (sub hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 11 ∣ x+1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx
      exact (hP x (sub (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hL,hn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (leaf' x hL c hc h2 hd ▸ hd))
    · intro x hx
      have hL := (Finset.mem_filter.mp hx).1
      exact ⟨pos x hL,(bd x (sub hL)).2⟩
    · norm_num [β]
  have hZ := zleaves_one (z:=11) (s:=4) (q0:=43) (by decide) (by decide) (by decide)
    (by intro k lo hi; interval_cases k <;> norm_num) (L:=L) (fun x hx => hP x (sub hx)) leaf'
  let C : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048 / 2047)
  let Z : ℚ := (121/118) * ((44/42) * (176/174))
  have hX : ∏ x ∈ L, β x ≤ C * Z := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 11 ∣ x+1) β, mul_comm]
    apply mul_le_mul hM _ (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [C,β])
    refine le_trans (Finset.prod_le_prod (fun x hx => (pos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (bd x (sub (Finset.mem_filter.mp hx).1)).2)) ?_
    exact hZ.trans (by norm_num [Z])
  apply table_close hm (master.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (a:=11) (b:=2) (by decide) (by decide) he) (by norm_num [C,β])
    (by norm_num [Z]) (le_refl Z)
  norm_num [C,β,Z]

/-- With these two forced simple primes the even component cannot be four. -/
theorem even_exponent_ge_five {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p) (hm : m % 4 = 2) : 5 ≤ m := by
  classical
  by_contra! bad
  have m2 : m = 2 := by omega
  subst m
  obtain ⟨h3,h5,_,_⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm
  have sub : ({3,5}:Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have eight : (8/5:ℚ) ≤ ∏ p ∈ P, (1+1/(p:ℚ)) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
      (fun p _ => by positivity) (fun p _ _ => by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity])
    calc
      (8/5 : ℚ) = (1+1/(3:ℚ))*(1+1/(5:ℚ)) := by norm_num
      _ ≤ ∏ p ∈ P, (1+1/(p:ℚ)) := by simpa using h
  have hpos : (0:ℚ) < ((11^e:ℕ):ℚ) := by positivity
  have big : (1:ℚ) < ((1+11^e:ℕ):ℚ)/((11^e:ℕ):ℚ) := by
    apply (lt_div_iff₀ hpos).mpr
    push_cast
    linarith
  have eqn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.balance_q hP
    (show 0 < 11 ^ e by positivity) E
  have hprod := mul_le_mul_of_nonneg_left eight
    (show 0 ≤ (1+1/(2:ℚ)^2)*(((1+11^e:ℕ):ℚ)/((11^e:ℕ):ℚ)) by positivity)
  rw [eqn] at hprod
  linarith

/-- Seven is forced throughout the repeated-eleven family when the even exponent is 2 mod 4. -/
theorem seven_divides (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (ha : padicValNat 2 n % 4 = 2) : 7 ∣ n := by
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨h11, simple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn single
  have mem11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hn⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect mem11
    (by decide) simple
  have ha' : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have he : 2 ≤ n.factorization 11 := ((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hn).mp
    (((single 11).mpr rfl).2.2)
  have seven := seven_mem hP E ha' (even_exponent_ge_five hP E ha') he
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp seven).1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨B, boundExceptional⟩ ⟨C, boundTail⟩
  refine ⟨max B C, ?_⟩
  intro n hn unique h64 ha h20 h28
  have h7 := seven_divides n hn unique ha
  rcases exponent_cases n hn unique h64 ha with he | he
  · exact (boundExceptional n hn unique h7 he ha h20 h28).trans (le_max_left B C)
  · exact (boundTail n hn unique h7 he ha h20 h28).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
