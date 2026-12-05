import Mathlib

/-!
# OEIS A389368: iterating a reaches 1

Source: https://oeis.org/A389368

Credit: @max-otc

Claim: iterating x -> a(x) from any starting index n ≥ 1 eventually reaches 1.
Conventions: offset 1. A007310(n) is 3n-2 for odd n and 3n-1 for even n. a(n) = (5k+1) with all factors 2 and 3 removed, where k = A007310(n).
The iteration treats a as a self-map of the positive integers (a(x) ≥ 1 for x ≥ 1).
-/

namespace OMA.S_oeis_a389368

/-- A007310(n): numbers congruent to 1 or 5 mod 6, offset 1. -/
def A007310 (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n - 2 else 3 * n - 1

/-- A389368(n) = (5k+1)/(2^r 3^s) with r, s maximal, k = A007310(n). -/
def a (n : ℕ) : ℕ :=
  (5 * A007310 n + 1) /
    (2 ^ (5 * A007310 n + 1).factorization 2 * 3 ^ (5 * A007310 n + 1).factorization 3)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, a^[m] n = 1 := by
  sorry

end OMA.S_oeis_a389368
