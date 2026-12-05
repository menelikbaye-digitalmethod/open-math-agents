import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 872, so 2^872 + 1 divides 2^a + 1.
-- Forced simple primes of n: 17547835073985096343806660481 (prime factor of 2^872 + 1); 43 <- 257 (prime factor of 2^872 + 1).
-- Contradiction: 11 divides both 17547835073985096343806660481 + 1 and 43 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_33137243899 : Nat.Prime 33137243899 := by
  refine lucas_primality 33137243899 (2 : ZMod 33137243899) ?_ (fun q hq hd => ?_)
  · rw [show 33137243899 - 1 = 33137243898 from by norm_num]
    reduce_mod_char
  · have e : 33137243899 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 113 ^ 1, 4443181 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 2 = 16568621949 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 16568621949 = ((33137243898 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 3 = 11045747966 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 11045747966 = ((18422866444 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 11 = 3012476718 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 3012476718 = ((26089263315 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 113 = 293249946 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 293249946 = ((9402151728 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33137243899 - 1) / 4443181 = 7458 from by norm_num]
      have h2 : (2 : ZMod 33137243899) ^ 7458 = ((2940881471 : ℕ) : ZMod 33137243899) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine lucas_primality 17547835073985096343806660481 (11 : ZMod 17547835073985096343806660481) ?_ (fun q hq hd => ?_)
  · rw [show 17547835073985096343806660481 - 1 = 17547835073985096343806660480 from by norm_num]
    reduce_mod_char
  · have e : 17547835073985096343806660481 - 1 = [2 ^ 7, 3 ^ 2, 5 ^ 1, 109 ^ 1, 881 ^ 1, 2687 ^ 1, 356299 ^ 1, 33137243899 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 2 = 8773917536992548171903330240 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 8773917536992548171903330240 = ((17547835073985096343806660480 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 3 = 5849278357995032114602220160 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 5849278357995032114602220160 = ((12844867780222037206157219952 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 5 = 3509567014797019268761332096 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 3509567014797019268761332096 = ((7604339284110852898290395306 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 109 = 160989312605367856365198720 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 160989312605367856365198720 = ((17547835073913038749768732545 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 881 = 19918087484659587223390080 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 19918087484659587223390080 = ((7076876944390057871797569075 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 2687 = 6530642007437698676519040 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 6530642007437698676519040 = ((5199683774697941326256538767 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 356299 = 49250306832141253115520 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 49250306832141253115520 = ((15633297874758345545609956107 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_33137243899).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (17547835073985096343806660481 - 1) / 33137243899 = 529550228361467520 from by norm_num]
      have h2 : (11 : ZMod 17547835073985096343806660481) ^ 529550228361467520 = ((1987871765185186896019255433 : ℕ) : ZMod 17547835073985096343806660481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `872` when a power of `3` is the only repeated odd prime power. -/
theorem k_d872 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 872 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 872 = (2 ^ 200) ^ 4 * 2 ^ 72 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 4 * 2 ^ 72 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g17547835073985096343806660481 : 17547835073985096343806660481 ∈ P :=
    S2 17547835073985096343806660481 prime_17547835073985096343806660481 (by norm_num) (hnz (by norm_num)) (R 17547835073985096343806660481 (by norm_num))
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 17547835073985096343806660481 g17547835073985096343806660481 43 g43 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 872) = 872 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d872 hP E (two_pow_add_one_dvd_of_odd_mul (d := 872) hD)
