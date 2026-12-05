import Mathlib

/-!
# OEIS A290694: coefficients of polynomials P(n, x) decomposing the Bernoulli numbers

Source: https://oeis.org/A290694
Credit: Sudharsan Rajendiran

A290694 is the triangle of numerators of the coefficients of the rational polynomials
`P_n(x) = Integral_{t=0..x} P'(n, t) dt` with `P'(n, x) = Sum_{j=0..n} (-1)^(n-j) Stirling2(n, j) j! x^j`.
So for `k > 0` the coefficient is `C_k(n) = [x^k] P_n(x) = (-1)^(n-k+1) Stirling2(n, k-1) (k-1)!/k`.
Peter Luschny's conjecture in the entry: for even `n`, `k` is a prime factor of Clausen(n) iff
`k = denominator(C_k(n))` iff `k` does not divide `Stirling2(n, k-1) (k-1)!`.

Conventions and added hypotheses: Clausen(n) (A160014(n,1)) is the product of the primes `p` with
`p - 1` dividing `n`; we take `n ≥ 2` even, since Clausen(0) is not a finite product. The entry says
`k > 0`, but at `k = 1` the middle condition holds trivially (`C_1(n) = 0` has denominator `1`) while
the other two fail, so we state the conjecture for `k ≥ 2`. The sign `(-1)^(n-k+1)` is written as
`(-1)^(n+k+1)` (same parity); it does not affect the denominator.
-/

namespace OMA.S_oeis_a290694

/-- `C_k(n) = [x^k] P_n(x) = (-1)^(n-k+1) Stirling2(n, k-1) (k-1)!/k` for `k > 0`. -/
def C (n k : ℕ) : ℚ :=
  (-1) ^ (n + k + 1) * ((Nat.stirlingSecond n (k - 1) * Nat.factorial (k - 1) : ℕ) : ℚ) / k

/-- Clausen(n): the product of the primes `p` with `p - 1` dividing `n` (for `n > 0`). -/
def clausen (n : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ n), p

theorem main : ∀ n k : ℕ, 2 ≤ n → Even n → 2 ≤ k →
    (k ∈ (clausen n).primeFactors ↔ k = (C n k).den) ∧
      (k = (C n k).den ↔ ¬ k ∣ Nat.stirlingSecond n (k - 1) * Nat.factorial (k - 1)) := by
  sorry

end OMA.S_oeis_a290694
