import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R2.H2.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, and
-- a = padicValNat 2 n is an odd multiple of 401 (a mod 802 = 401).  This case is impossible, so any bound works.

namespace S17E1052L401

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- Section 1. A Lucas certificate for the prime factor 18885983617 of 2^401 + 1.
-- 2^401 + 1 = 3 * 18885983617 * P28 * P41 * P43 (factorization from factordb.com; only the divisibility by
-- 18885983617 is used and it is checked below by norm_num).  18885983617 - 1 = 2^7 * 3^2 * 401 * 40883.
-- The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char).

theorem cast_ne_one_401 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

theorem pr401_18885983617 : Nat.Prime 18885983617 := by
  refine lucas_primality 18885983617 (15 : ZMod 18885983617) ?_ (fun q hq hd => ?_)
  · rw [show 18885983617 - 1 = 18885983616 from by norm_num]
    reduce_mod_char
  · have e : 18885983617 - 1 = [2 ^ 7, 3 ^ 2, 401 ^ 1, 40883 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 2 = 9442991808 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 9442991808 = ((18885983616 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_401 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 3 = 6295327872 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 6295327872 = ((55734618 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_401 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 401 = 47097216 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 47097216 = ((4096 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_401 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18885983617 - 1) / 40883 = 461952 from by norm_num]
      have h2 : (15 : ZMod 18885983617) ^ 461952 = ((16030710709 : ℕ) : ZMod 18885983617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_401 (by norm_num) (by norm_num)

-- Section 2. The class a = 401 mod 802 is impossible when the exponent of 3 is 19.
-- If a is an odd multiple of 401 then 2^401 + 1 divides 2^a + 1, so its prime factor 18885983617 is a simple prime
-- of n (facts, part S2).  3^19 + 1 = 4 * 2851 * 101917, so 2851 is a simple prime of n (S7).
-- 18885983617 + 1 = 2 * 31 * 304612639 and 2851 + 1 = 2^2 * 23 * 31: the prime 31 divides p + 1 for the two
-- different simple primes p = 2851 and p = 18885983617, but it can divide n only once (S3).
theorem not_odd_mul_401 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    m % (2 * 401) ≠ 401 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 401) h
  have epow : (2 : ℕ) ^ 401 = 2 ^ 200 * 2 ^ 201 := by rw [← pow_add]
  rw [epow] at hd
  have qbig0 : 18885983617 ∣ 2 ^ 200 * 2 ^ 201 + 1 := ⟨273456752950111233770209742738125544179296932917510272859902519160450420930473816224283697394900459786404692609, by norm_num⟩
  have gbig0 : 18885983617 ∈ P := S2 18885983617 pr401_18885983617 (by norm_num) (hnz (by norm_num)) (qbig0.trans hd)
  have g2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2851 g2851 18885983617 gbig0 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_401 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 19)
    (hc : padicValNat 2 n % 802 = 401) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h9 : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num)).trans h9
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_401 hP E
  rw [ha] at t1
  exact t1 hc

end S17E1052L401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ _ _ _ _ _ _ _ _ => ?_⟩
  exact (S17E1052L401.no_upn_401 h hiff he hc).elim
