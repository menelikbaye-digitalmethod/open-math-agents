import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R2.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4328, so 2^4328 + 1 divides 2^a + 1.
-- Forced simple primes of n: 4975304872015884192244033889 (prime factor of 2^4328 + 1); 19 <- 4975304872015884192244033889 (prime factor of 2^4328 + 1).
-- Contradiction: 5 divides both 4975304872015884192244033889 + 1 and 19 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_28484406989713 : Nat.Prime 28484406989713 := by
  refine lucas_primality 28484406989713 (5 : ZMod 28484406989713) ?_ (fun q hq hd => ?_)
  · rw [show 28484406989713 - 1 = 28484406989712 from by norm_num]
    reduce_mod_char
  · have e : 28484406989713 - 1 = [2 ^ 4, 3 ^ 4, 17 ^ 1, 19 ^ 1, 109 ^ 1, 624271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 2 = 14242203494856 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 14242203494856 = ((28484406989712 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 3 = 9494802329904 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 9494802329904 = ((24610248752800 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 17 = 1675553352336 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 1675553352336 = ((395905596017 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 19 = 1499179315248 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 1499179315248 = ((11493584904059 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 109 = 261324834768 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 261324834768 = ((15979054943709 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28484406989713 - 1) / 624271 = 45628272 from by norm_num]
      have h2 : (5 : ZMod 28484406989713) ^ 45628272 = ((27147343386970 : ℕ) : ZMod 28484406989713) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4975304872015884192244033889 : Nat.Prime 4975304872015884192244033889 := by
  refine lucas_primality 4975304872015884192244033889 (3 : ZMod 4975304872015884192244033889) ?_ (fun q hq hd => ?_)
  · rw [show 4975304872015884192244033889 - 1 = 4975304872015884192244033888 from by norm_num]
    reduce_mod_char
  · have e : 4975304872015884192244033889 - 1 = [2 ^ 5, 13 ^ 1, 541 ^ 1, 3559 ^ 1, 218069 ^ 1, 28484406989713 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 2 = 2487652436007942096122016944 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 2487652436007942096122016944 = ((4975304872015884192244033888 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 13 = 382715759385837245557233376 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 382715759385837245557233376 = ((1824990656428976601435827219 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 541 = 9196496990787216621523168 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 9196496990787216621523168 = ((3722463154562687081845373171 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 3559 = 1397950230968216968880032 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 1397950230968216968880032 = ((1671166909578604634062807020 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 218069 = 22815278063438105334752 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 22815278063438105334752 = ((1199136665057261577440668395 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_28484406989713).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4975304872015884192244033889 - 1) / 28484406989713 = 174667665498976 from by norm_num]
      have h2 : (3 : ZMod 4975304872015884192244033889) ^ 174667665498976 = ((2026516292938837068083563835 : ℕ) : ZMod 4975304872015884192244033889) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `4328` when a power of `3` is the only repeated odd prime power. -/
theorem k_d4328 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 4328 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 4328 = (2 ^ 200) ^ 21 * 2 ^ 128 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 21 * 2 ^ 128 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4975304872015884192244033889 : 4975304872015884192244033889 ∈ P :=
    S2 4975304872015884192244033889 prime_4975304872015884192244033889 (by norm_num) (hnz (by norm_num)) (R 4975304872015884192244033889 (by norm_num))
  have g19 : 19 ∈ P :=
    S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4975304872015884192244033889 g4975304872015884192244033889 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4975304872015884192244033889 g4975304872015884192244033889 19 g19 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R2_H3_R1.H1 := by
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
  have hD : n.factorization 2 % (2 * 4328) = 4328 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d4328 hP E (two_pow_add_one_dvd_of_odd_mul (d := 4328) hD)
