import OMAStatements.S_oeis_a243888
import Mathlib

-- Reduction oeis-a243888.R1 of A243888: for the primes p = 2n^2 + 26n + 11, 2^p - 1 is not prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A243888 to the primes p with 2p + 1 composite
Credit: @loopstudioapp

Every p = f(n) = 2n^2 + 26n + 11 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). What is left is 2p + 1 composite,
split into p = 1 mod 3 (H1, where 3 divides 2p + 1) and p = 2 mod 3 (H2).
-/

namespace OMA.R_oeis_a243888_R1

open OMA.S_oeis_a243888

/-- The primes p = f(n) with p = 1 mod 3, so that 3 divides 2p + 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 107 → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 2 mod 3 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (f n).Prime → f n ≠ 107 → f n % 3 = 2 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

lemma two_pow_gt {p : ℕ} (h5 : 5 ≤ p) : 2 * p + 2 < 2 ^ p := by
  induction p, h5 using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

lemma euler_mersenne {p : ℕ} (h4 : p % 4 = 3) (hq : (2 * p + 1).Prime) (h5 : 5 ≤ p) :
    ¬ (2 ^ p - 1).Prime := by
  intro hM
  haveI := Fact.mk hq
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff (show 2 * p + 1 ≠ 2 by omega)).2 (Or.inr (by omega))
  have h20 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hpow := (ZMod.euler_criterion (2 * p + 1) h20).1 hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  have hdvd : 2 * p + 1 ∣ 2 ^ p - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, hpow, Nat.cast_one, sub_self]
  rcases hM.eq_one_or_self_of_dvd _ hdvd with h | h
  · omega
  · have := two_pow_gt h5
    omega

lemma f_mod_four (n : ℕ) : f n % 4 = 3 := by
  have hA : (n ^ 2 + n) % 2 = 0 := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self n)
  unfold f
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a243888.main := by
  intro h1 h2 n hn hp hx
  have h4 := f_mod_four n
  have h5 : 5 ≤ f n := by
    unfold f
    omega
  have h3 : f n % 3 = 1 ∨ f n % 3 = 2 := by
    by_contra hc
    have h0 : f n % 3 = 0 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  rcases h3 with h3 | h3
  · exact h1 n hn hp hx h3
  · by_cases hq : (2 * f n + 1).Prime
    · exact euler_mersenne h4 hq h5
    · exact h2 n hn hp hx h3 hq

end OMA.R_oeis_a243888_R1
