import Mathlib

/-!
# The S-sequence enumerating divisors of n² + 1

Source: https://arxiv.org/abs/2405.03552, Section 5 and properties 1–3 of the abstract
(Anton Shakov, Polynomials whose divisors are enumerated by SL₂(ℕ₀))

The sequence S on the positive integers is given by S(1) = 0, S(2) = 1, S(3) = 1 and, for
k ≥ 1, S(4k) = 2S(2k) − S(k), S(4k+1) = 2S(2k) + S(2k+1), S(4k+2) = 2S(2k+1) + S(2k),
S(4k+3) = 2S(2k+1) − S(k). Any S satisfying these equations (the value at 0 is
irrelevant) has the following properties stated in the abstract:
1. S(2ⁿ) = S(2ⁿ⁺¹ − 1) = n for every n;
2. for every n ≥ 0 the fibre {k ≥ 1 : S(k) = n} has exactly τ(n² + 1) elements, where τ
   counts divisors;
3. for n ≥ 1, n² + 1 is prime if and only if that fibre is {2ⁿ, 2ⁿ⁺¹ − 1}. (At n = 0 the
   fibre is {1} = {2⁰, 2¹ − 1} while 1 is not prime, so the range n ≥ 1 is used.)
-/

namespace OMA.S_arxiv_2405_03552

theorem main : ∀ S : ℕ → ℤ, S 1 = 0 → S 2 = 1 → S 3 = 1 →
    (∀ k, 1 ≤ k → S (4 * k) = 2 * S (2 * k) - S k) →
    (∀ k, 1 ≤ k → S (4 * k + 1) = 2 * S (2 * k) + S (2 * k + 1)) →
    (∀ k, 1 ≤ k → S (4 * k + 2) = 2 * S (2 * k + 1) + S (2 * k)) →
    (∀ k, 1 ≤ k → S (4 * k + 3) = 2 * S (2 * k + 1) - S k) →
    (∀ n : ℕ, S (2 ^ n) = n ∧ S (2 ^ (n + 1) - 1) = n) ∧
    (∀ n : ℕ, {k : ℕ | 1 ≤ k ∧ S k = n}.ncard = (n ^ 2 + 1).divisors.card) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n ^ 2 + 1).Prime ↔ {k : ℕ | 1 ≤ k ∧ S k = n} = {2 ^ n, 2 ^ (n + 1) - 1})) := by
  sorry

end OMA.S_arxiv_2405_03552
