import Mathlib

/-!
# OEIS A268298: coefficients of Sum_{n in Z} x^n (1 - x^n)^(3n)

Source: https://oeis.org/A268298
Credit: @max-otc

Claim (conjecture on the site): for n > 0, a(n) = 1 if and only if n = 3^k for some k ≥ 0.
Conventions: offset 0. The n = 0 term is 1. A term with n > 0 is the polynomial x^n (1 - x^n)^(3n).
A term with n = -m < 0 is rewritten as (-1)^m x^(3m^2 - m) (1 - x^m)^(-3m), expanded as
sum_k choose(3m+k-1, k) x^(mk). This matches the formula given on the page.
-/

namespace OMA.S_oeis_a268298

open Polynomial

/-- Coefficient of x^N in the bilateral sum: the n = 0 term, then n > 0 terms, then the terms
for n = -m rewritten as (-1)^m x^(3m^2-m) (1-x^m)^(-3m). -/
noncomputable def a (N : ℕ) : ℤ :=
  (if N = 0 then 1 else 0)
  + ∑ n ∈ Finset.Icc 1 N, ((X ^ n * (1 - X ^ n) ^ (3 * n) : ℤ[X]).coeff N)
  + ∑ m ∈ Finset.Icc 1 N,
      (if 3 * m ^ 2 - m ≤ N ∧ m ∣ (N - (3 * m ^ 2 - m)) then
        (-1) ^ m * (Nat.choose (3 * m + (N - (3 * m ^ 2 - m)) / m - 1)
          ((N - (3 * m ^ 2 - m)) / m) : ℤ)
       else 0)

theorem main : ∀ n : ℕ, 0 < n → (a n = 1 ↔ ∃ k : ℕ, n = 3 ^ k) := by
  sorry

end OMA.S_oeis_a268298
