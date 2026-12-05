import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @quenzburn
-- Structure adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H1 (credit there: @ReSparkOS, PR #59131); new forced-prime chain for d = 1688.
-- The class is empty, so A = 0 works: a is an odd multiple of 1688, so 2^1688 + 1 divides 2^a + 1.
-- Forced simple primes of n: 257 | 2^1688+1; 94529 | 2^1688+1; 43 | 257+1; 5 | 94529+1; 23 | 94529+1; 137 | 94529+1; 11 | 43+1.
-- Contradiction: 23 divides both 94529+1 and 137+1.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `a` is not an odd multiple of `1688` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1688 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1688 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1688 = (2 ^ 200) ^ 8 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 8 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 :=
    S2 257 (by norm_num) (by norm_num) (by norm_num) (R 257 (by norm_num))
  have g94529 :=
    S2 94529 (by norm_num) (by norm_num) (by norm_num) (R 94529 (by norm_num))
  have g43 :=
    S1 43 (by norm_num) (by norm_num) (by norm_num) 257 g257 (by norm_num)
  have g5 :=
    S1 5 (by norm_num) (by norm_num) (by norm_num) 94529 g94529 (by norm_num)
  have g23 :=
    S1 23 (by norm_num) (by norm_num) (by norm_num) 94529 g94529 (by norm_num)
  have g137 :=
    S1 137 (by norm_num) (by norm_num) (by norm_num) 94529 g94529 (by norm_num)
  have g11 :=
    S1 11 (by norm_num) (by norm_num) (by norm_num) 43 g43 (by norm_num)
  exact absurd (S3 23 (by norm_num) (by norm_num) (by norm_num) 94529 g94529 137 g137 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hD : n.factorization 2 % (2 * 1688) = 1688 := by
    rwa [ha]
  exact OMA.Helpers.k_d1688 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1688) hD)
