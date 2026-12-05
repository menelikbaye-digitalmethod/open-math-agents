import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1208, so 2^1208 + 1 divides 2^a + 1.
-- Forced simple primes of n: 609912029 <- 53058511043237064262021661839681 (prime factor of 2^1208 + 1); 13 <- 609912029 <- 53058511043237064262021661839681 (prime factor of 2^1208 + 1).
-- Contradiction: 7 divides both 609912029 + 1 and 13 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_173624569 : Nat.Prime 173624569 := by
  refine lucas_primality 173624569 (7 : ZMod 173624569) ?_ (fun q hq hd => ?_)
  · rw [show 173624569 - 1 = 173624568 from by norm_num]
    reduce_mod_char
  · have e : 173624569 - 1 = [2 ^ 3, 3 ^ 1, 13 ^ 1, 97 ^ 1, 5737 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (173624569 - 1) / 2 = 86812284 from by norm_num]
      have h2 : (7 : ZMod 173624569) ^ 86812284 = ((173624568 : ℕ) : ZMod 173624569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (173624569 - 1) / 3 = 57874856 from by norm_num]
      have h2 : (7 : ZMod 173624569) ^ 57874856 = ((44811130 : ℕ) : ZMod 173624569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (173624569 - 1) / 13 = 13355736 from by norm_num]
      have h2 : (7 : ZMod 173624569) ^ 13355736 = ((87557774 : ℕ) : ZMod 173624569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (173624569 - 1) / 97 = 1789944 from by norm_num]
      have h2 : (7 : ZMod 173624569) ^ 1789944 = ((125790216 : ℕ) : ZMod 173624569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (173624569 - 1) / 5737 = 30264 from by norm_num]
      have h2 : (7 : ZMod 173624569) ^ 30264 = ((142254819 : ℕ) : ZMod 173624569) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_35790914947 : Nat.Prime 35790914947 := by
  refine lucas_primality 35790914947 (2 : ZMod 35790914947) ?_ (fun q hq hd => ?_)
  · rw [show 35790914947 - 1 = 35790914946 from by norm_num]
    reduce_mod_char
  · have e : 35790914947 - 1 = [2 ^ 1, 3 ^ 1, 17 ^ 1, 53 ^ 1, 431 ^ 1, 15361 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 2 = 17895457473 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 17895457473 = ((35790914946 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 3 = 11930304982 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 11930304982 = ((9262170235 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 17 = 2105347938 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 2105347938 = ((27560055487 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 53 = 675300282 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 675300282 = ((16547681251 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 431 = 83041566 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 83041566 = ((14599671420 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35790914947 - 1) / 15361 = 2329986 from by norm_num]
      have h2 : (2 : ZMod 35790914947) ^ 2329986 = ((15566042769 : ℕ) : ZMod 35790914947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_53058511043237064262021661839681 : Nat.Prime 53058511043237064262021661839681 := by
  refine lucas_primality 53058511043237064262021661839681 (19 : ZMod 53058511043237064262021661839681) ?_ (fun q hq hd => ?_)
  · rw [show 53058511043237064262021661839681 - 1 = 53058511043237064262021661839680 from by norm_num]
    reduce_mod_char
  · have e : 53058511043237064262021661839681 - 1 = [2 ^ 6, 3 ^ 3, 5 ^ 1, 7 ^ 1, 151 ^ 1, 677 ^ 1, 1381 ^ 1, 173624569 ^ 1, 35790914947 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 2 = 26529255521618532131010830919840 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 26529255521618532131010830919840 = ((53058511043237064262021661839680 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 3 = 17686170347745688087340553946560 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 17686170347745688087340553946560 = ((17843519701417398596665145929197 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 5 = 10611702208647412852404332367936 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 10611702208647412852404332367936 = ((29511257308544584508520947681885 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 7 = 7579787291891009180288808834240 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 7579787291891009180288808834240 = ((35645041406620658656598511764393 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 151 = 351380867836007048092858687680 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 351380867836007048092858687680 = ((23902422596506520037867917655374 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 677 = 78372985292816933917314123840 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 78372985292816933917314123840 = ((12746112816181680414165268603609 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 1381 = 38420355570772675063013513280 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 38420355570772675063013513280 = ((11770157509802043130241921740647 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_173624569).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 173624569 = 305593334796051037350720 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 305593334796051037350720 = ((36613210752022629630794647679500 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_35790914947).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (53058511043237064262021661839681 - 1) / 35790914947 = 1482457520904601429440 from by norm_num]
      have h2 : (19 : ZMod 53058511043237064262021661839681) ^ 1482457520904601429440 = ((8736863268697849838338450734367 : ℕ) : ZMod 53058511043237064262021661839681) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_609912029 : Nat.Prime 609912029 := by
  refine lucas_primality 609912029 (2 : ZMod 609912029) ?_ (fun q hq hd => ?_)
  · rw [show 609912029 - 1 = 609912028 from by norm_num]
    reduce_mod_char
  · have e : 609912029 - 1 = [2 ^ 2, 11 ^ 1, 59 ^ 1, 103 ^ 1, 2281 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (609912029 - 1) / 2 = 304956014 from by norm_num]
      have h2 : (2 : ZMod 609912029) ^ 304956014 = ((609912028 : ℕ) : ZMod 609912029) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (609912029 - 1) / 11 = 55446548 from by norm_num]
      have h2 : (2 : ZMod 609912029) ^ 55446548 = ((380412025 : ℕ) : ZMod 609912029) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (609912029 - 1) / 59 = 10337492 from by norm_num]
      have h2 : (2 : ZMod 609912029) ^ 10337492 = ((407307359 : ℕ) : ZMod 609912029) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (609912029 - 1) / 103 = 5921476 from by norm_num]
      have h2 : (2 : ZMod 609912029) ^ 5921476 = ((250062101 : ℕ) : ZMod 609912029) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (609912029 - 1) / 2281 = 267388 from by norm_num]
      have h2 : (2 : ZMod 609912029) ^ 267388 = ((56612256 : ℕ) : ZMod 609912029) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1208` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1208 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1208 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1208 = (2 ^ 200) ^ 6 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53058511043237064262021661839681 : 53058511043237064262021661839681 ∈ P :=
    S2 53058511043237064262021661839681 prime_53058511043237064262021661839681 (by norm_num) (hnz (by norm_num)) (R 53058511043237064262021661839681 (by norm_num))
  have g609912029 : 609912029 ∈ P :=
    S1 609912029 prime_609912029 (by norm_num) (hnz (by norm_num)) 53058511043237064262021661839681 g53058511043237064262021661839681 (by norm_num)
  have g13 : 13 ∈ P :=
    S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 609912029 g609912029 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 609912029 g609912029 13 g13 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 1208) = 1208 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1208 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1208) hD)
