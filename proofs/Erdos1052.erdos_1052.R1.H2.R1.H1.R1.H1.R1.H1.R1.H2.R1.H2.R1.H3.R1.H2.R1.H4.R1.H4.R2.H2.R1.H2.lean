import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4504, so 2^4504 + 1 divides 2^a + 1.
-- Forced simple primes of n: 257 (prime factor of 2^4504 + 1); 66158065584378473947201 (prime factor of 2^4504 + 1).
-- Contradiction: 43 divides both 257 + 1 and 66158065584378473947201 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_150366613 : Nat.Prime 150366613 := by
  refine lucas_primality 150366613 (2 : ZMod 150366613) ?_ (fun q hq hd => ?_)
  · rw [show 150366613 - 1 = 150366612 from by norm_num]
    reduce_mod_char
  · have e : 150366613 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 1139141 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 2 = 75183306 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 75183306 = ((150366612 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 3 = 50122204 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 50122204 = ((70711397 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 11 = 13669692 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 13669692 = ((41805737 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (150366613 - 1) / 1139141 = 132 from by norm_num]
      have h2 : (2 : ZMod 150366613) ^ 132 = ((72662757 : ℕ) : ZMod 150366613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3308065487 : Nat.Prime 3308065487 := by
  refine lucas_primality 3308065487 (10 : ZMod 3308065487) ?_ (fun q hq hd => ?_)
  · rw [show 3308065487 - 1 = 3308065486 from by norm_num]
    reduce_mod_char
  · have e : 3308065487 - 1 = [2 ^ 1, 11 ^ 1, 150366613 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 2 = 1654032743 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 1654032743 = ((3308065486 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 11 = 300733226 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 300733226 = ((2169249501 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_150366613).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3308065487 - 1) / 150366613 = 22 from by norm_num]
      have h2 : (10 : ZMod 3308065487) ^ 22 = ((1724399334 : ℕ) : ZMod 3308065487) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_19848392923 : Nat.Prime 19848392923 := by
  refine lucas_primality 19848392923 (2 : ZMod 19848392923) ?_ (fun q hq hd => ?_)
  · rw [show 19848392923 - 1 = 19848392922 from by norm_num]
    reduce_mod_char
  · have e : 19848392923 - 1 = [2 ^ 1, 3 ^ 1, 3308065487 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 2 = 9924196461 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 9924196461 = ((19848392922 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 3 = 6616130974 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 6616130974 = ((15261280082 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3308065487).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19848392923 - 1) / 3308065487 = 6 from by norm_num]
      have h2 : (2 : ZMod 19848392923) ^ 6 = ((64 : ℕ) : ZMod 19848392923) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_66158065584378473947201 : Nat.Prime 66158065584378473947201 := by
  refine lucas_primality 66158065584378473947201 (31 : ZMod 66158065584378473947201) ?_ (fun q hq hd => ?_)
  · rw [show 66158065584378473947201 - 1 = 66158065584378473947200 from by norm_num]
    reduce_mod_char
  · have e : 66158065584378473947201 - 1 = [2 ^ 6, 3 ^ 2, 5 ^ 2, 137 ^ 1, 563 ^ 1, 3001 ^ 1, 19848392923 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 2 = 33079032792189236973600 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 33079032792189236973600 = ((66158065584378473947200 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 3 = 22052688528126157982400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 22052688528126157982400 = ((7686689511802212029922 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 5 = 13231613116875694789440 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 13231613116875694789440 = ((58018443935458048392436 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 137 = 482905588207142145600 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 482905588207142145600 = ((28074120286003822111247 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 563 = 117509885585041694400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 117509885585041694400 = ((41809167221090281815178 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 3001 = 22045340081432347200 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 22045340081432347200 = ((44903903941555493264936 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_19848392923).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (66158065584378473947201 - 1) / 19848392923 = 3333169886400 from by norm_num]
      have h2 : (31 : ZMod 66158065584378473947201) ^ 3333169886400 = ((52213447264363955391512 : ℕ) : ZMod 66158065584378473947201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `4504` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4504 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4504 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4504 = (2 ^ 200) ^ 22 * 2 ^ 104 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 22 * 2 ^ 104 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g66158065584378473947201 : 66158065584378473947201 ∈ P :=
    S2 66158065584378473947201 prime_66158065584378473947201 (by norm_num) (hnz (by norm_num)) (R 66158065584378473947201 (by norm_num))
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 66158065584378473947201 g66158065584378473947201 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 4504) = 4504 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4504 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4504) hD)
