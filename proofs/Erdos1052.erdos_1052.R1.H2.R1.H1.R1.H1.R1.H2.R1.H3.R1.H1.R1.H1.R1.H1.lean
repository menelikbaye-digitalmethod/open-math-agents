import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, and
-- a = padicValNat 2 n is an odd multiple of 353 (a mod 706 = 353).  This case is impossible, so any bound works.

namespace S7E1052L353

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 37-digit prime factor P37 of 2^353 + 1.
-- 2^353 + 1 = 3 * P37 * P70 (factorization from factordb.com; only the divisibility by P37 is used and it is
-- checked below by norm_num).  Each certificate gives a base `a` and the prime factors of p - 1 (with
-- multiplicity); the modular powers are evaluated by reduce_mod_char.

theorem cert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem pr353_22165207135937 : Nat.Prime 22165207135937 :=
  cert 3 [2, 2, 2, 2, 2, 2, 659, 1217, 431833] (by norm_num) (by reduce_mod_char) (by norm_num)
    (by simp; reduce_mod_char; decide)

theorem pr353_20390349929234344504446761 : Nat.Prime 20390349929234344504446761 :=
  cert 15 [2, 2, 2, 5, 11, 19, 83, 1325771, 22165207135937] (by norm_num) (by reduce_mod_char)
    (by simp [pr353_22165207135937]; norm_num) (by simp; reduce_mod_char; decide)

theorem pr353_3803909572078746837295094051706948091 : Nat.Prime 3803909572078746837295094051706948091 :=
  cert 10 [2, 3, 5, 23, 31, 31, 353, 797, 20390349929234344504446761] (by norm_num) (by reduce_mod_char)
    (by simp [pr353_20390349929234344504446761]; norm_num) (by simp; reduce_mod_char; decide)

-- Section 2. The class a = 353 mod 706 is impossible.
-- If a is an odd multiple of 353 then 2^353 + 1 divides 2^a + 1, so its prime factor P37 is a simple prime
-- of n; 419 divides P37 + 1, so 419 is a simple prime of n; and 5 divides both 419 + 1 = 420 and 389 + 1 = 390,
-- where 389 is forced by 3^19 + 1 = 4 * 2851 * 101917 and 101917 + 1 = 2 * 131 * 389.  The prime 5 has two sources.
theorem not_odd_mul_353 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    m % (2 * 353) ≠ 353 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 353) h
  have g101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 101917 g101917 (by norm_num)
  have e353 : (2 : ℕ) ^ 353 = 2 ^ 176 * 2 ^ 177 := by rw [← pow_add]
  rw [e353] at hd
  have qbig : 3803909572078746837295094051706948091 ∣ 2 ^ 176 * 2 ^ 177 + 1 := ⟨4823455600153457123123528511439005754353486053287558671089866841839923, by norm_num⟩
  have gbig : 3803909572078746837295094051706948091 ∈ P := S2 3803909572078746837295094051706948091 pr353_3803909572078746837295094051706948091 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g419 : 419 ∈ P := S1 419 (by norm_num) (by norm_num) (hnz (by norm_num)) 3803909572078746837295094051706948091 gbig (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 419 g419 389 g389 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_353 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 19)
    (hc : padicValNat 2 n % 706 = 353) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_353 hP E
  rw [ha] at t1
  exact t1 hc

end S7E1052L353

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ => ?_⟩
  exact (S7E1052L353.no_upn_353 h hiff he hc).elim
