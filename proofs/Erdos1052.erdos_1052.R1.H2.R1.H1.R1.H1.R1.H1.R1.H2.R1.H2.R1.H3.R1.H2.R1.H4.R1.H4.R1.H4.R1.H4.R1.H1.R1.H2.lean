import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1576, so 2^1576 + 1 divides 2^a + 1.
-- Forced simple primes of n: 199 <- 397 <- 10321 <- 2972447 <- 29582957743223 <- 16655723119873239323195041 (prime factor of 2^1576 + 1).
-- Contradiction: 5 ^ 2 divides 199 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_371316733 : Nat.Prime 371316733 := by
  refine lucas_primality 371316733 (2 : ZMod 371316733) ?_ (fun q hq hd => ?_)
  · rw [show 371316733 - 1 = 371316732 from by norm_num]
    reduce_mod_char
  · have e : 371316733 - 1 = [2 ^ 2, 3 ^ 1, 47 ^ 1, 571 ^ 1, 1153 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (371316733 - 1) / 2 = 185658366 from by norm_num]
      have h2 : (2 : ZMod 371316733) ^ 185658366 = ((371316732 : ℕ) : ZMod 371316733) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (371316733 - 1) / 3 = 123772244 from by norm_num]
      have h2 : (2 : ZMod 371316733) ^ 123772244 = ((169307985 : ℕ) : ZMod 371316733) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (371316733 - 1) / 47 = 7900356 from by norm_num]
      have h2 : (2 : ZMod 371316733) ^ 7900356 = ((278444345 : ℕ) : ZMod 371316733) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (371316733 - 1) / 571 = 650292 from by norm_num]
      have h2 : (2 : ZMod 371316733) ^ 650292 = ((12931641 : ℕ) : ZMod 371316733) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (371316733 - 1) / 1153 = 322044 from by norm_num]
      have h2 : (2 : ZMod 371316733) ^ 322044 = ((249751698 : ℕ) : ZMod 371316733) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := by
  refine lucas_primality 16655723119873239323195041 (21 : ZMod 16655723119873239323195041) ?_ (fun q hq hd => ?_)
  · rw [show 16655723119873239323195041 - 1 = 16655723119873239323195040 from by norm_num]
    reduce_mod_char
  · have e : 16655723119873239323195041 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 1, 13 ^ 1, 197 ^ 1, 1879 ^ 1, 19419649 ^ 1, 371316733 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 2 = 8327861559936619661597520 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 8327861559936619661597520 = ((16655723119873239323195040 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 3 = 5551907706624413107731680 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 5551907706624413107731680 = ((5945599591175104013586570 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 5 = 3331144623974647864639008 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 3331144623974647864639008 = ((388408111339641018505243 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 13 = 1281209470759479947938080 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 1281209470759479947938080 = ((8829479095833901461233200 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 197 = 84546817867376849356320 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 84546817867376849356320 = ((8551685926551729124698881 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 1879 = 8864142160656327473760 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 8864142160656327473760 = ((779039947489723553949774 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 19419649 = 857673746825868960 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 857673746825868960 = ((10999671115962652719823991 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_371316733).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16655723119873239323195041 - 1) / 371316733 = 44855837724590880 from by norm_num]
      have h2 : (21 : ZMod 16655723119873239323195041) ^ 44855837724590880 = ((5077060346908228058689019 : ℕ) : ZMod 16655723119873239323195041) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_29582957743223 : Nat.Prime 29582957743223 := by
  refine lucas_primality 29582957743223 (5 : ZMod 29582957743223) ?_ (fun q hq hd => ?_)
  · rw [show 29582957743223 - 1 = 29582957743222 from by norm_num]
    reduce_mod_char
  · have e : 29582957743223 - 1 = [2 ^ 1, 13 ^ 2, 15349 ^ 1, 5702231 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29582957743223 - 1) / 2 = 14791478871611 from by norm_num]
      have h2 : (5 : ZMod 29582957743223) ^ 14791478871611 = ((29582957743222 : ℕ) : ZMod 29582957743223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29582957743223 - 1) / 13 = 2275612134094 from by norm_num]
      have h2 : (5 : ZMod 29582957743223) ^ 2275612134094 = ((22403267255914 : ℕ) : ZMod 29582957743223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29582957743223 - 1) / 15349 = 1927354078 from by norm_num]
      have h2 : (5 : ZMod 29582957743223) ^ 1927354078 = ((22562114871791 : ℕ) : ZMod 29582957743223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (29582957743223 - 1) / 5702231 = 5187962 from by norm_num]
      have h2 : (5 : ZMod 29582957743223) ^ 5187962 = ((8761758039731 : ℕ) : ZMod 29582957743223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `1576` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1576 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1576 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1576 = (2 ^ 200) ^ 7 * 2 ^ 176 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 7 * 2 ^ 176 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16655723119873239323195041 : 16655723119873239323195041 ∈ P :=
    S2 16655723119873239323195041 prime_16655723119873239323195041 (by norm_num) (hnz (by norm_num)) (R 16655723119873239323195041 (by norm_num))
  have g29582957743223 : 29582957743223 ∈ P :=
    S1 29582957743223 prime_29582957743223 (by norm_num) (hnz (by norm_num)) 16655723119873239323195041 g16655723119873239323195041 (by norm_num)
  have g2972447 : 2972447 ∈ P :=
    S1 2972447 (by norm_num) (by norm_num) (hnz (by norm_num)) 29582957743223 g29582957743223 (by norm_num)
  have g10321 : 10321 ∈ P :=
    S1 10321 (by norm_num) (by norm_num) (hnz (by norm_num)) 2972447 g2972447 (by norm_num)
  have g397 : 397 ∈ P :=
    S1 397 (by norm_num) (by norm_num) (hnz (by norm_num)) 10321 g10321 (by norm_num)
  have g199 : 199 ∈ P :=
    S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 397 g397 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 1576) = 1576 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1576 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1576) hD)
