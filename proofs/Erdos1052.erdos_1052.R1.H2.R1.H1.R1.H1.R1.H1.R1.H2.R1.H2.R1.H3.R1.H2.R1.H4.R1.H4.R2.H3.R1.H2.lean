import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4808, so 2^4808 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1551683025454905306461456353 (prime factor of 2^4808 + 1); 17863 <- 1551683025454905306461456353 (prime factor of 2^4808 + 1).
-- Contradiction: 11 divides both 1551683025454905306461456353 + 1 and 17863 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_95504749 : Nat.Prime 95504749 := by
  refine lucas_primality 95504749 (11 : ZMod 95504749) ?_ (fun q hq hd => ?_)
  · rw [show 95504749 - 1 = 95504748 from by norm_num]
    reduce_mod_char
  · have e : 95504749 - 1 = [2 ^ 2, 3 ^ 1, 67 ^ 1, 118787 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95504749 - 1) / 2 = 47752374 from by norm_num]
      have h2 : (11 : ZMod 95504749) ^ 47752374 = ((95504748 : ℕ) : ZMod 95504749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95504749 - 1) / 3 = 31834916 from by norm_num]
      have h2 : (11 : ZMod 95504749) ^ 31834916 = ((25713811 : ℕ) : ZMod 95504749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95504749 - 1) / 67 = 1425444 from by norm_num]
      have h2 : (11 : ZMod 95504749) ^ 1425444 = ((9198111 : ℕ) : ZMod 95504749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (95504749 - 1) / 118787 = 804 from by norm_num]
      have h2 : (11 : ZMod 95504749) ^ 804 = ((30940470 : ℕ) : ZMod 95504749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1551683025454905306461456353 : Nat.Prime 1551683025454905306461456353 := by
  refine lucas_primality 1551683025454905306461456353 (5 : ZMod 1551683025454905306461456353) ?_ (fun q hq hd => ?_)
  · rw [show 1551683025454905306461456353 - 1 = 1551683025454905306461456352 from by norm_num]
    reduce_mod_char
  · have e : 1551683025454905306461456353 - 1 = [2 ^ 5, 3 ^ 2, 601 ^ 1, 5666407 ^ 1, 16565453 ^ 1, 95504749 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 2 = 775841512727452653230728176 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 775841512727452653230728176 = ((1551683025454905306461456352 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 3 = 517227675151635102153818784 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 517227675151635102153818784 = ((255577936738767579766365140 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 601 = 2581835316896681042365152 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 2581835316896681042365152 = ((897478901755172757816776250 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 5666407 = 273838964524592975136 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 273838964524592975136 = ((1080498223078146165257260635 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 16565453 = 93669821492651321184 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 93669821492651321184 = ((236318899121330349641853220 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_95504749).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1551683025454905306461456353 - 1) / 95504749 = 16247181859562871648 from by norm_num]
      have h2 : (5 : ZMod 1551683025454905306461456353) ^ 16247181859562871648 = ((60855291334453171427380185 : ℕ) : ZMod 1551683025454905306461456353) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `4808` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4808 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4808 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4808 = (2 ^ 200) ^ 24 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 24 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1551683025454905306461456353 : 1551683025454905306461456353 ∈ P :=
    S2 1551683025454905306461456353 prime_1551683025454905306461456353 (by norm_num) (hnz (by norm_num)) (R 1551683025454905306461456353 (by norm_num))
  have g17863 : 17863 ∈ P :=
    S1 17863 (by norm_num) (by norm_num) (hnz (by norm_num)) 1551683025454905306461456353 g1551683025454905306461456353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 1551683025454905306461456353 g1551683025454905306461456353 17863 g17863 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 4808) = 4808 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4808 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4808) hD)
