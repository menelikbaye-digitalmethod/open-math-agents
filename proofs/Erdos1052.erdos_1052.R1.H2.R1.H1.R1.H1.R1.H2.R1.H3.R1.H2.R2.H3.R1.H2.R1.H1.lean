import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R2.H3.R1.H2.R1.H1.
--
-- 3 the only repeated odd prime of the unitary perfect number n, exponent 19, and a = padicValNat 2 n an odd
-- multiple of 524 (a mod 1048 = 524): there is no such n, so any bound works.
--
-- Argument (the forced-root method of the reduction). As a is an odd multiple of 524, 2^524 + 1 divides
-- 2^a + 1. The prime q = 1271332666556177 divides 2^524 + 1 (checked by the kernel), so q is a simple prime
-- of n. q + 1 = 2 * 3 * 499 * 424626809137, so 499 is a simple prime of n, and 499 + 1 = 2^2 * 5^3: the
-- square 5^2 would divide n, but 3 is the only repeated odd prime. Contradiction.
--
-- q is certified prime by a chain of three Lucas certificates (`luc`, exponentiations by the kernel):
--   q - 1 = 2^4 * 7 * 131 * 86650263533 (primitive root 3),
--   86650263533 - 1 = 2^2 * 7 * 3094652269 (primitive root 2),
--   3094652269 - 1 = 2^2 * 3^2 * 85962563 (primitive root 2), and 85962563 is checked by norm_num.

namespace S49c524

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

/-- Lucas test: `p + 1` is prime if `p` is the product of the primes in `l`, `a ^ p = 1` and
`a ^ (p / x) ≠ 1` for `x ∈ l` (powers by binary recursion, so that the kernel can check them). -/
theorem luc {p : ℕ} (a : ZMod (p + 1)) (l : List ℕ) (hl : ∀ x ∈ l, x.Prime)
    (h : p = l.prod ∧ npowBinRecAuto p a = 1 ∧ ∀ x ∈ l, npowBinRecAuto (p / x) a ≠ 1) :
    (p + 1).Prime := by
  have e (k) : a ^ k = npowBinRecAuto k a := by
    change npowRecAuto k a = _; rw [npowRec_eq_npowBinRec]
  refine lucas_primality _ a (by simpa [e] using h.2.1) fun q hq hd => ?_
  rw [Nat.add_sub_cancel, h.1, Prime.dvd_prod_iff hq.prime] at hd
  obtain ⟨x, hx, hqx⟩ := hd
  rw [Nat.add_sub_cancel, e, (Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]
  exact h.2.2 x hx

/-- The class a = 524 mod 1048 is impossible for the exponent 19. -/
theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p)
    (h : m % (2 * 524) = 524) : False := by
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP (N := {3}) (prime_dvd_prime_pow (by norm_num)) E
  have h1 : Nat.Prime 3094652269 := luc 2 [2, 2, 3, 3, 85962563] (by norm_num) (by decide +kernel)
  have h2 : Nat.Prime 86650263533 := luc 2 [2, 2, 7, 3094652269] (by simp [h1]; norm_num) (by decide +kernel)
  have h3 : Nat.Prime 1271332666556177 :=
    luc 3 [2, 2, 2, 2, 7, 131, 86650263533] (by simp [h2]; norm_num) (by decide +kernel)
  have gq := S2 _ h3 (by norm_num) (by simp)
    ((Nat.dvd_of_mod_eq_zero (by decide +kernel)).trans (two_pow_add_one_dvd_of_odd_mul (d := 524) h))
  exact S6 5 (by norm_num) (by norm_num) (by simp) 499
    (S1 499 (by norm_num) (by norm_num) (by simp) _ gq (by norm_num)) (by norm_num)

end S49c524

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hc
  intros
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact S49c524.kill hP E (by omega)
