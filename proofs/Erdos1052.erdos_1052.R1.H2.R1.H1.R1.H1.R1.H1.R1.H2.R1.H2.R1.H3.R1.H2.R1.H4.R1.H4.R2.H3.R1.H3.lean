import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4696, so 2^4696 + 1 divides 2^a + 1.
-- Forced simple primes of n: 131489 (prime factor of 2^4696 + 1); 957329954441330777289506711969 (prime factor of 2^4696 + 1).
-- Contradiction: 5 divides both 131489 + 1 and 957329954441330777289506711969 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_49284901 : Nat.Prime 49284901 := by
  refine lucas_primality 49284901 (2 : ZMod 49284901) ?_ (fun q hq hd => ?_)
  · rw [show 49284901 - 1 = 49284900 from by norm_num]
    reduce_mod_char
  · have e : 49284901 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 2, 7 ^ 1, 7823 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49284901 - 1) / 2 = 24642450 from by norm_num]
      have h2 : (2 : ZMod 49284901) ^ 24642450 = ((49284900 : ℕ) : ZMod 49284901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49284901 - 1) / 3 = 16428300 from by norm_num]
      have h2 : (2 : ZMod 49284901) ^ 16428300 = ((6274073 : ℕ) : ZMod 49284901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49284901 - 1) / 5 = 9856980 from by norm_num]
      have h2 : (2 : ZMod 49284901) ^ 9856980 = ((39925233 : ℕ) : ZMod 49284901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49284901 - 1) / 7 = 7040700 from by norm_num]
      have h2 : (2 : ZMod 49284901) ^ 7040700 = ((23264505 : ℕ) : ZMod 49284901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (49284901 - 1) / 7823 = 6300 from by norm_num]
      have h2 : (2 : ZMod 49284901) ^ 6300 = ((22925172 : ℕ) : ZMod 49284901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_957329954441330777289506711969 : Nat.Prime 957329954441330777289506711969 := by
  refine lucas_primality 957329954441330777289506711969 (3 : ZMod 957329954441330777289506711969) ?_ (fun q hq hd => ?_)
  · rw [show 957329954441330777289506711969 - 1 = 957329954441330777289506711968 from by norm_num]
    reduce_mod_char
  · have e : 957329954441330777289506711969 - 1 = [2 ^ 5, 11 ^ 1, 157 ^ 1, 587 ^ 1, 5477 ^ 1, 8951 ^ 1, 12213863 ^ 1, 49284901 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 2 = 478664977220665388644753355984 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 478664977220665388644753355984 = ((957329954441330777289506711968 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 11 = 87029995858302797935409701088 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 87029995858302797935409701088 = ((620738956414447140167369343778 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 157 = 6097643021919304313945902624 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 6097643021919304313945902624 = ((424256539083151371378015742712 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 587 = 1630885782693919552452311264 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 1630885782693919552452311264 = ((612751448876099964432786532514 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 5477 = 174790935629236950390634784 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 174790935629236950390634784 = ((155057063912382026278569930406 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 8951 = 106952290743082424007318368 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 106952290743082424007318368 = ((306026896641843238051667536573 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 12213863 = 78380603617490287658336 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 78380603617490287658336 = ((440942441341079369357113330129 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_49284901).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (957329954441330777289506711969 - 1) / 49284901 = 19424406563002546708768 from by norm_num]
      have h2 : (3 : ZMod 957329954441330777289506711969) ^ 19424406563002546708768 = ((713045645690355599150577193822 : ℕ) : ZMod 957329954441330777289506711969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `4696` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4696 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4696 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4696 = (2 ^ 200) ^ 23 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 23 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g131489 : 131489 ∈ P :=
    S2 131489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 131489 (by norm_num))
  have g957329954441330777289506711969 : 957329954441330777289506711969 ∈ P :=
    S2 957329954441330777289506711969 prime_957329954441330777289506711969 (by norm_num) (hnz (by norm_num)) (R 957329954441330777289506711969 (by norm_num))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 131489 g131489 957329954441330777289506711969 g957329954441330777289506711969 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 4696) = 4696 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4696 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4696) hD)
