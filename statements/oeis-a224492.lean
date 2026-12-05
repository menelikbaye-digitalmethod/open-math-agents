import Mathlib

/-!
# OEIS A224492: existence of a(n)

Source: https://oeis.org/A224492
Credit: @max-otc

Claim (conjecture): for every n ≥ 1 there is a positive integer k such that, with p the n-th prime,
q = 2k p^2 - 1, r = 2k q^2 - 1, s = 2k r^2 - 1, t = 2k s^2 - 1 are all prime, so that a(n) exists.
Conventions: offset 1, p(n) = Nat.nth Nat.Prime (n-1), k ≥ 1. The formulas for q, r, s, t are taken from the comments, which fix the title's typo (k*2*r^2-1 appearing twice).
Not stated here: the actual values of a(n) (the least such k).
-/

namespace OMA.S_oeis_a224492

/-- One step of the chain: x ↦ 2*k*x^2 - 1. For k ≥ 1 and x ≥ 1 the value is at least 1, so there is no truncation issue. -/
def step (k x : ℕ) : ℕ := 2 * k * x ^ 2 - 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧
    (step k (Nat.nth Nat.Prime (n - 1))).Prime ∧
    (step k (step k (Nat.nth Nat.Prime (n - 1)))).Prime ∧
    (step k (step k (step k (Nat.nth Nat.Prime (n - 1))))).Prime ∧
    (step k (step k (step k (step k (Nat.nth Nat.Prime (n - 1)))))).Prime := by
  sorry

end OMA.S_oeis_a224492
