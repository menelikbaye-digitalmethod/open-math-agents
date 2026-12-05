import OMAStatements.S_oeis_a217496
import Mathlib

-- Reduction oeis-a217496.R1 of A217496: Primes of the form 2*n^2 + 50*n + 23.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A217496 to the primes p with 2p + 1 composite

Every p = f(n) = 2n^2 + 50n + 23 is 3 mod 4, since n(n + 1) is even. If q = 2p + 1 is
prime then q = 7 mod 8, so 2 is a square mod q and Euler's criterion gives
2^p = 2^((q - 1)/2) = 1 mod q. Hence q divides 2^p - 1, and 2^p - 1 > q since p >= 5,
so 2^p - 1 is not prime (Euler's classical argument). Also f(n) is divisible by 5 when
n = 1 or 4 mod 5, so a prime value (which is at least 23) is 1 or 3 mod 5. What is left is
2p + 1 composite, split into p = 1 mod 5 (H1, n = 2 or 3 mod 5) and p = 3 mod 5
(H2, n = 0 mod 5).
-/

namespace OMA.R_oeis_a217496_R1

open OMA.S_oeis_a217496

/-- The primes p = f(n) with p = 1 mod 5 and 2p + 1 composite. -/
def H1 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 5 = 1 → ¬ (2 * f n + 1).Prime →
    ¬ (2 ^ f n - 1).Prime

/-- The primes p = f(n) with p = 3 mod 5 and 2p + 1 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, (f n).Prime → f n % 5 = 3 → ¬ (2 * f n + 1).Prime →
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
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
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

/-- f(n) mod 5 depends only on n mod 5: it is 3, 0, 1, 1, 0 for n = 0, 1, 2, 3, 4. -/
lemma f_mod_five (n : ℕ) : f n % 5 = 0 ∨ f n % 5 = 1 ∨ f n % 5 = 3 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 5 ∧ n = 5 * q + r :=
    ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 5).symm⟩
  have key : f (5 * q + r) = 5 * (10 * q ^ 2 + 4 * q * r + 50 * q + 10 * r) +
      (2 * r ^ 2 + 23) := by
    unfold f
    ring
  rw [key]
  generalize 10 * q ^ 2 + 4 * q * r + 50 * q + 10 * r = A
  interval_cases r <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217496.main := by
  intro h1 h2 n hp
  have h4 := f_mod_four n
  have h5 : 23 ≤ f n := by
    unfold f
    omega
  have h3 : f n % 5 = 1 ∨ f n % 5 = 3 := by
    rcases f_mod_five n with h0 | h | h
    · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · exact Or.inl h
    · exact Or.inr h
  by_cases hq : (2 * f n + 1).Prime
  · exact euler_mersenne h4 hq (by omega)
  · rcases h3 with h3 | h3
    · exact h1 n hp h3 hq
    · exact h2 n hp h3 hq

end OMA.R_oeis_a217496_R1
