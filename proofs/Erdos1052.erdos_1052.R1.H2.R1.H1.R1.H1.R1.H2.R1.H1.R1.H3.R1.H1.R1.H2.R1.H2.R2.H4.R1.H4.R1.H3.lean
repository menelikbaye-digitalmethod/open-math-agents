import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1448, so 2^1448 + 1 divides 2^a + 1.
-- Forced simple primes of n: 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1); 2790019 <- 314001128134468111824455232504871308929 (prime factor of 2^1448 + 1).
-- Contradiction: 5 divides both 314001128134468111824455232504871308929 + 1 and 2790019 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_54788053 : Nat.Prime 54788053 := by
  refine lucas_primality 54788053 (5 : ZMod 54788053) ?_ (fun q hq hd => ?_)
  · rw [show 54788053 - 1 = 54788052 from by norm_num]
    reduce_mod_char
  · have e : 54788053 - 1 = [2 ^ 2, 3 ^ 1, 11 ^ 1, 415061 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54788053 - 1) / 2 = 27394026 from by norm_num]
      have h2 : (5 : ZMod 54788053) ^ 27394026 = ((54788052 : ℕ) : ZMod 54788053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54788053 - 1) / 3 = 18262684 from by norm_num]
      have h2 : (5 : ZMod 54788053) ^ 18262684 = ((16642777 : ℕ) : ZMod 54788053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54788053 - 1) / 11 = 4980732 from by norm_num]
      have h2 : (5 : ZMod 54788053) ^ 4980732 = ((4713115 : ℕ) : ZMod 54788053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (54788053 - 1) / 415061 = 132 from by norm_num]
      have h2 : (5 : ZMod 54788053) ^ 132 = ((10770718 : ℕ) : ZMod 54788053) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_328728319 : Nat.Prime 328728319 := by
  refine lucas_primality 328728319 (3 : ZMod 328728319) ?_ (fun q hq hd => ?_)
  · rw [show 328728319 - 1 = 328728318 from by norm_num]
    reduce_mod_char
  · have e : 328728319 - 1 = [2 ^ 1, 3 ^ 1, 54788053 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (328728319 - 1) / 2 = 164364159 from by norm_num]
      have h2 : (3 : ZMod 328728319) ^ 164364159 = ((328728318 : ℕ) : ZMod 328728319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (328728319 - 1) / 3 = 109576106 from by norm_num]
      have h2 : (3 : ZMod 328728319) ^ 109576106 = ((31671603 : ℕ) : ZMod 328728319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_54788053).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (328728319 - 1) / 54788053 = 6 from by norm_num]
      have h2 : (3 : ZMod 328728319) ^ 6 = ((729 : ℕ) : ZMod 328728319) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_7889479657 : Nat.Prime 7889479657 := by
  refine lucas_primality 7889479657 (5 : ZMod 7889479657) ?_ (fun q hq hd => ?_)
  · rw [show 7889479657 - 1 = 7889479656 from by norm_num]
    reduce_mod_char
  · have e : 7889479657 - 1 = [2 ^ 3, 3 ^ 1, 328728319 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7889479657 - 1) / 2 = 3944739828 from by norm_num]
      have h2 : (5 : ZMod 7889479657) ^ 3944739828 = ((7889479656 : ℕ) : ZMod 7889479657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7889479657 - 1) / 3 = 2629826552 from by norm_num]
      have h2 : (5 : ZMod 7889479657) ^ 2629826552 = ((2763958818 : ℕ) : ZMod 7889479657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_328728319).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7889479657 - 1) / 328728319 = 24 from by norm_num]
      have h2 : (5 : ZMod 7889479657) ^ 24 = ((4661779161 : ℕ) : ZMod 7889479657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_20481089189573 : Nat.Prime 20481089189573 := by
  refine lucas_primality 20481089189573 (2 : ZMod 20481089189573) ?_ (fun q hq hd => ?_)
  · rw [show 20481089189573 - 1 = 20481089189572 from by norm_num]
    reduce_mod_char
  · have e : 20481089189573 - 1 = [2 ^ 2, 11 ^ 1, 59 ^ 1, 7889479657 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20481089189573 - 1) / 2 = 10240544594786 from by norm_num]
      have h2 : (2 : ZMod 20481089189573) ^ 10240544594786 = ((20481089189572 : ℕ) : ZMod 20481089189573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20481089189573 - 1) / 11 = 1861917199052 from by norm_num]
      have h2 : (2 : ZMod 20481089189573) ^ 1861917199052 = ((2855524962378 : ℕ) : ZMod 20481089189573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20481089189573 - 1) / 59 = 347137104908 from by norm_num]
      have h2 : (2 : ZMod 20481089189573) ^ 347137104908 = ((8215210952366 : ℕ) : ZMod 20481089189573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_7889479657).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (20481089189573 - 1) / 7889479657 = 2596 from by norm_num]
      have h2 : (2 : ZMod 20481089189573) ^ 2596 = ((2486994915363 : ℕ) : ZMod 20481089189573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1869149729 : Nat.Prime 1869149729 := by
  refine lucas_primality 1869149729 (3 : ZMod 1869149729) ?_ (fun q hq hd => ?_)
  · rw [show 1869149729 - 1 = 1869149728 from by norm_num]
    reduce_mod_char
  · have e : 1869149729 - 1 = [2 ^ 5, 17 ^ 1, 53 ^ 1, 241 ^ 1, 269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1869149729 - 1) / 2 = 934574864 from by norm_num]
      have h2 : (3 : ZMod 1869149729) ^ 934574864 = ((1869149728 : ℕ) : ZMod 1869149729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1869149729 - 1) / 17 = 109949984 from by norm_num]
      have h2 : (3 : ZMod 1869149729) ^ 109949984 = ((1511463628 : ℕ) : ZMod 1869149729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1869149729 - 1) / 53 = 35266976 from by norm_num]
      have h2 : (3 : ZMod 1869149729) ^ 35266976 = ((1745644676 : ℕ) : ZMod 1869149729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1869149729 - 1) / 241 = 7755808 from by norm_num]
      have h2 : (3 : ZMod 1869149729) ^ 7755808 = ((1750791976 : ℕ) : ZMod 1869149729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1869149729 - 1) / 269 = 6948512 from by norm_num]
      have h2 : (3 : ZMod 1869149729) ^ 6948512 = ((420983178 : ℕ) : ZMod 1869149729) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2692629810207157 : Nat.Prime 2692629810207157 := by
  refine lucas_primality 2692629810207157 (2 : ZMod 2692629810207157) ?_ (fun q hq hd => ?_)
  · rw [show 2692629810207157 - 1 = 2692629810207156 from by norm_num]
    reduce_mod_char
  · have e : 2692629810207157 - 1 = [2 ^ 2, 3 ^ 1, 120047 ^ 1, 1869149729 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2692629810207157 - 1) / 2 = 1346314905103578 from by norm_num]
      have h2 : (2 : ZMod 2692629810207157) ^ 1346314905103578 = ((2692629810207156 : ℕ) : ZMod 2692629810207157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2692629810207157 - 1) / 3 = 897543270069052 from by norm_num]
      have h2 : (2 : ZMod 2692629810207157) ^ 897543270069052 = ((2123245156898770 : ℕ) : ZMod 2692629810207157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2692629810207157 - 1) / 120047 = 22429796748 from by norm_num]
      have h2 : (2 : ZMod 2692629810207157) ^ 22429796748 = ((1283939636620294 : ℕ) : ZMod 2692629810207157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1869149729).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2692629810207157 - 1) / 1869149729 = 1440564 from by norm_num]
      have h2 : (2 : ZMod 2692629810207157) ^ 1440564 = ((1142820972207204 : ℕ) : ZMod 2692629810207157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_314001128134468111824455232504871308929 : Nat.Prime 314001128134468111824455232504871308929 := by
  refine lucas_primality 314001128134468111824455232504871308929 (3 : ZMod 314001128134468111824455232504871308929) ?_ (fun q hq hd => ?_)
  · rw [show 314001128134468111824455232504871308929 - 1 = 314001128134468111824455232504871308928 from by norm_num]
    reduce_mod_char
  · have e : 314001128134468111824455232504871308929 - 1 = [2 ^ 7, 53 ^ 1, 181 ^ 1, 4637 ^ 1, 20481089189573 ^ 1, 2692629810207157 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 2 = 157000564067234055912227616252435654464 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 157000564067234055912227616252435654464 = ((314001128134468111824455232504871308928 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 53 = 5924549587442794562725570424620213376 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 5924549587442794562725570424620213376 = ((301701435677779699958342162816906268958 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 181 = 1734812862621370783560526146435753088 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 1734812862621370783560526146435753088 = ((1544258114966603632316511733035079851 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 4637 = 67716439105988378655263151284207744 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 67716439105988378655263151284207744 = ((98911026501215958519347124753063702822 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_20481089189573).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 20481089189573 = 15331270970409487510699136 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 15331270970409487510699136 = ((273784708613649271953345027720331066219 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2692629810207157).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (314001128134468111824455232504871308929 - 1) / 2692629810207157 = 116615038184662484427904 from by norm_num]
      have h2 : (3 : ZMod 314001128134468111824455232504871308929) ^ 116615038184662484427904 = ((268841587421186147976844417048561259332 : ℕ) : ZMod 314001128134468111824455232504871308929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1448` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1448 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1448 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1448 = (2 ^ 200) ^ 7 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g314001128134468111824455232504871308929 : 314001128134468111824455232504871308929 ∈ P :=
    S2 314001128134468111824455232504871308929 prime_314001128134468111824455232504871308929 (by norm_num) (hnz (by norm_num)) (R 314001128134468111824455232504871308929 (by norm_num))
  have g2790019 : 2790019 ∈ P :=
    S1 2790019 (by norm_num) (by norm_num) (hnz (by norm_num)) 314001128134468111824455232504871308929 g314001128134468111824455232504871308929 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 314001128134468111824455232504871308929 g314001128134468111824455232504871308929 2790019 g2790019 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1448) = 1448 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1448 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1448) hD)
