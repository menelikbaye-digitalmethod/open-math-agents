import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3448, so 2^3448 + 1 divides 2^a + 1.
-- Forced simple primes of n: 148364611617059392599025409 (prime factor of 2^3448 + 1); 478579 <- 148364611617059392599025409 (prime factor of 2^3448 + 1).
-- Contradiction: 5 divides both 148364611617059392599025409 + 1 and 478579 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_74215911901 : Nat.Prime 74215911901 := by
  refine lucas_primality 74215911901 (6 : ZMod 74215911901) ?_ (fun q hq hd => ?_)
  · rw [show 74215911901 - 1 = 74215911900 from by norm_num]
    reduce_mod_char
  · have e : 74215911901 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 2, 13 ^ 1, 19029721 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 2 = 37107955950 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 37107955950 = ((74215911900 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 3 = 24738637300 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 24738637300 = ((38966471664 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 5 = 14843182380 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 14843182380 = ((67691212277 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 13 = 5708916300 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 5708916300 = ((38367760957 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (74215911901 - 1) / 19029721 = 3900 from by norm_num]
      have h2 : (6 : ZMod 74215911901) ^ 3900 = ((73518400421 : ℕ) : ZMod 74215911901) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_10093364018537 : Nat.Prime 10093364018537 := by
  refine lucas_primality 10093364018537 (3 : ZMod 10093364018537) ?_ (fun q hq hd => ?_)
  · rw [show 10093364018537 - 1 = 10093364018536 from by norm_num]
    reduce_mod_char
  · have e : 10093364018537 - 1 = [2 ^ 3, 17 ^ 1, 74215911901 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 2 = 5046682009268 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 5046682009268 = ((10093364018536 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 17 = 593727295208 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 593727295208 = ((4019431299924 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_74215911901).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (10093364018537 - 1) / 74215911901 = 136 from by norm_num]
      have h2 : (3 : ZMod 10093364018537) ^ 136 = ((1749282516231 : ℕ) : ZMod 10093364018537) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_148364611617059392599025409 : Nat.Prime 148364611617059392599025409 := by
  refine lucas_primality 148364611617059392599025409 (3 : ZMod 148364611617059392599025409) ?_ (fun q hq hd => ?_)
  · rw [show 148364611617059392599025409 - 1 = 148364611617059392599025408 from by norm_num]
    reduce_mod_char
  · have e : 148364611617059392599025409 - 1 = [2 ^ 8, 7 ^ 1, 431 ^ 1, 673 ^ 1, 28279 ^ 1, 10093364018537 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 2 = 74182305808529696299512704 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 74182305808529696299512704 = ((148364611617059392599025408 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 7 = 21194944516722770371289344 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 21194944516722770371289344 = ((64425703656146420640551113 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 431 = 344233437626587917863168 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 344233437626587917863168 = ((17975021999551401234177463 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 673 = 220452617558780672509696 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 220452617558780672509696 = ((15815850389806391516250451 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 28279 = 5246458913577544913152 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 5246458913577544913152 = ((93138401754690063549112110 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_10093364018537).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (148364611617059392599025409 - 1) / 10093364018537 = 14699223305984 from by norm_num]
      have h2 : (3 : ZMod 148364611617059392599025409) ^ 14699223305984 = ((7822362639918036330698551 : ℕ) : ZMod 148364611617059392599025409) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `3448` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3448 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3448 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3448 = (2 ^ 200) ^ 17 * 2 ^ 48 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 17 * 2 ^ 48 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g148364611617059392599025409 : 148364611617059392599025409 ∈ P :=
    S2 148364611617059392599025409 prime_148364611617059392599025409 (by norm_num) (hnz (by norm_num)) (R 148364611617059392599025409 (by norm_num))
  have g478579 : 478579 ∈ P :=
    S1 478579 (by norm_num) (by norm_num) (hnz (by norm_num)) 148364611617059392599025409 g148364611617059392599025409 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 148364611617059392599025409 g148364611617059392599025409 478579 g478579 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H2_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 3448) = 3448 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d3448 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3448) hD)
