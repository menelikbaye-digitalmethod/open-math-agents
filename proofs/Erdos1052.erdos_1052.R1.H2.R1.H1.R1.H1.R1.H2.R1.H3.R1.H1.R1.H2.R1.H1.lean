import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, and
-- a = padicValNat 2 n is an odd multiple of 269 (a mod 538 = 269).  This case is impossible, so any bound works.

namespace S7E1052L269

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 24-digit prime factor P24 of 2^269 + 1.
-- 2^269 + 1 = 3 * P24 * P57 (factorization from factordb.com; only the divisibility by P24 is used and it is
-- checked below by norm_num).  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

theorem cast_ne_one_269 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

theorem pr269_369054083513 : Nat.Prime 369054083513 := by
  refine lucas_primality 369054083513 (3 : ZMod 369054083513) ?_ (fun q hq hd => ?_)
  · rw [show 369054083513 - 1 = 369054083512 from by norm_num]
    reduce_mod_char
  · have e : 369054083513 - 1 = [2 ^ 3, 17 ^ 1, 643 ^ 1, 4220269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 2 = 184527041756 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 184527041756 = ((369054083512 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 17 = 21709063736 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 21709063736 = ((271010599587 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 643 = 573956584 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 573956584 = ((53075430438 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (369054083513 - 1) / 4220269 = 87448 from by norm_num]
      have h2 : (3 : ZMod 369054083513) ^ 87448 = ((213836757029 : ℕ) : ZMod 369054083513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)

theorem pr269_424255915796187428893811 : Nat.Prime 424255915796187428893811 := by
  refine lucas_primality 424255915796187428893811 (7 : ZMod 424255915796187428893811) ?_ (fun q hq hd => ?_)
  · rw [show 424255915796187428893811 - 1 = 424255915796187428893810 from by norm_num]
    reduce_mod_char
  · have e : 424255915796187428893811 - 1 = [2 ^ 1, 5 ^ 1, 13 ^ 1, 269 ^ 1, 32873221 ^ 1, 369054083513 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 2 = 212127957898093714446905 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 212127957898093714446905 = ((424255915796187428893810 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 5 = 84851183159237485778762 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 84851183159237485778762 = ((567580892332317598252 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 13 = 32635070445860571453370 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 32635070445860571453370 = ((392354055340458269836995 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 269 = 1577159538275789698490 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 1577159538275789698490 = ((424255915796187420505203 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 32873221 = 12905821300449610 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 12905821300449610 = ((269965585924723862185407 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr269_369054083513).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (424255915796187428893811 - 1) / 369054083513 = 1149576538370 from by norm_num]
      have h2 : (7 : ZMod 424255915796187428893811) ^ 1149576538370 = ((178188638043881412347579 : ℕ) : ZMod 424255915796187428893811) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one_269 (by norm_num) (by norm_num)

-- Section 2. The class a = 269 mod 538 is impossible.
-- If a is an odd multiple of 269 then 2^269 + 1 divides 2^a + 1, so its prime factor P24 is a simple prime
-- of n.  P24 + 1 = 2^2 * 3 * 17 * 83 * 233 * 13513 * 7958146857029, so 13513 is a simple prime of n; and 233 divides
-- both P24 + 1 and 13513 + 1 = 2 * 29 * 233.  The prime 233 has two sources in the balance equation.
-- (This argument does not use the value of the exponent of 3.)
theorem not_odd_mul_269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    m % (2 * 269) ≠ 269 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 269) h
  have epow : (2 : ℕ) ^ 269 = 2 ^ 134 * 2 ^ 135 := by rw [← pow_add]
  rw [epow] at hd
  have qbig0 : 424255915796187428893811 ∣ 2 ^ 134 * 2 ^ 135 + 1 := ⟨2235841056575359074628191215124987594855173497154896695483, by norm_num⟩
  have gbig0 : 424255915796187428893811 ∈ P := S2 424255915796187428893811 pr269_424255915796187428893811 (by norm_num) (hnz (by norm_num)) (qbig0.trans hd)
  have g13513 : 13513 ∈ P := S1 13513 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 gbig0 (by norm_num)
  exact absurd (S3 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 gbig0 13513 g13513 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_269 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 19)
    (hc : padicValNat 2 n % 538 = 269) : False := by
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
  have t1 := not_odd_mul_269 hP E
  rw [ha] at t1
  exact t1 hc

end S7E1052L269

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ => ?_⟩
  exact (S7E1052L269.no_upn_269 h hiff he hc).elim
