import OMAStatements.S_oeis_a324643
import Mathlib

-- Problem: OEIS A324643: numbers k with bitand(2k, sigma(k))/2 = k = bitand(k, sigma(k) - k)
-- Upstream: statements/oeis-a324643.lean (declaration OMA.S_oeis_a324643.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

/-!
Disproof of the statement "every term of OEIS A324643 is even".

OEIS A324643 is due to Antti Karttunen (Mar 14 2019); the entry conjectures that the sequence
has no odd terms. The counterexample below was found by our own sieve search over odd `k`.

Counterexample: `k = 45130909725 = 3^4 * 5^2 * 11^2 * 184189`, which is odd, with `184189` prime.
By multiplicativity of the sum of divisors,
`sigma k = 121 * 31 * 133 * 184190 = 91889259770`, so `sigma k - k = 46758350045`, and
`(2k &&& sigma k) / 2 = k` and `k &&& (sigma k - k) = k` are checked on the literals.

The sum of divisors is never computed by enumerating the divisors of `k`: it is evaluated through
`ArithmeticFunction.isMultiplicative_sigma` and `ArithmeticFunction.sigma_one_apply_prime_pow`.

AI-assisted (Claude).
-/

namespace OMA.D324643

open OMA.S_oeis_a324643

lemma prime_184189 : Nat.Prime 184189 := by norm_num

lemma mul_congr {a b a' b' : ℕ} (h1 : a = a') (h2 : b = b') : a * b = a' * b' := by
  subst h1 h2; rfl

lemma e3 : ArithmeticFunction.sigma 1 (3 ^ 4) = 121 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide

lemma e5 : ArithmeticFunction.sigma 1 (5 ^ 2) = 31 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]; decide

lemma e11 : ArithmeticFunction.sigma 1 (11 ^ 2) = 133 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]; decide

lemma ep : ArithmeticFunction.sigma 1 (184189 ^ 1) = 184190 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow prime_184189]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma factorization : (45130909725 : ℕ) = 3 ^ 4 * (5 ^ 2 * (11 ^ 2 * 184189 ^ 1)) := by norm_num

lemma c1 : Nat.Coprime (3 ^ 4) (5 ^ 2 * (11 ^ 2 * 184189 ^ 1)) := by norm_num
lemma c2 : Nat.Coprime (5 ^ 2) (11 ^ 2 * 184189 ^ 1) := by norm_num
lemma c3 : Nat.Coprime (11 ^ 2) (184189 ^ 1) := by norm_num

/-! The lemmas below are term-mode chains: no rewriting under `sigma`, so the elaborator is never
asked to compare two values of `sigma` by unfolding them. -/

lemma k3 : ArithmeticFunction.sigma 1 (11 ^ 2 * 184189 ^ 1) = 133 * 184190 :=
  (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c3).trans (mul_congr e11 ep)

lemma k2 : ArithmeticFunction.sigma 1 (5 ^ 2 * (11 ^ 2 * 184189 ^ 1)) = 31 * (133 * 184190) :=
  (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2).trans (mul_congr e5 k3)

lemma k1 : ArithmeticFunction.sigma 1 (3 ^ 4 * (5 ^ 2 * (11 ^ 2 * 184189 ^ 1))) =
    121 * (31 * (133 * 184190)) :=
  (ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1).trans (mul_congr e3 k2)

lemma arith : (121 * (31 * (133 * 184190)) : ℕ) = 91889259770 := by norm_num

lemma key : ArithmeticFunction.sigma 1 45130909725 = 91889259770 :=
  (congrArg (ArithmeticFunction.sigma 1) factorization).trans (k1.trans arith)

lemma sigma_eq : sigma 45130909725 = 91889259770 :=
  (ArithmeticFunction.sigma_one_apply 45130909725).symm.trans key

lemma P_witness : P 45130909725 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [sigma_eq]; decide
  · rw [sigma_eq]; decide

end OMA.D324643

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324643.main) := by
  intro h
  obtain ⟨r, hr⟩ := h 45130909725 OMA.D324643.P_witness
  omega
