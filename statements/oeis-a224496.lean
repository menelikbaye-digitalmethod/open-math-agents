import Mathlib

/-!
# OEIS A224496: existence of k with a prime chain

Source: https://oeis.org/A224496

Credit: @max-otc

Claim in words: for every n ≥ 1, with p(n) the n-th prime, there is a positive integer k such that
q = 2k p^2 + 1, r = 2k q^2 + 1, s = 2k r^2 + 1, t = 2k s^2 + 1 are all prime (so a(n) exists).
Conventions: offset 1, p(1) = 2, and k ≥ 1. The chain is the one given in the OEIS comments (q, r, s, t).
Not stated here: the exact values of a(n), the smallest such k.
-/

namespace OMA.S_oeis_a224496

/-- One step of the chain: x maps to 2*k*x^2 + 1. -/
def step (k x : ℕ) : ℕ := 2 * k * x ^ 2 + 1

/-- Conjecture: for every n ≥ 1 there is k ≥ 1 such that the four iterates of step k starting at
the n-th prime are all prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧
    (Nat.Prime (step k (Nat.nth Nat.Prime (n - 1))) ∧
     Nat.Prime (step k (step k (Nat.nth Nat.Prime (n - 1)))) ∧
     Nat.Prime (step k (step k (step k (Nat.nth Nat.Prime (n - 1))))) ∧
     Nat.Prime (step k (step k (step k (step k (Nat.nth Nat.Prime (n - 1))))))) := by
  sorry

end OMA.S_oeis_a224496
