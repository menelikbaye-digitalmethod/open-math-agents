import Mathlib

/-!
# Laurent's formula for the prime counting function

Source: https://mathoverflow.net/questions/510652
Credit: @zarnab222-dev

The source states: for n > 5 we have
pi(n) = 2 + sum_{k=5}^{n} (exp(2 pi i (k-1)!/k) - 1) / (exp(-2 pi i/k) - 1),
a formula proved by P.M.H. Laurent in 1898, and asks whether it is useful for anything.
This states that formula for every natural number n > 5, as an equality of complex numbers, where pi(n)
is Nat.primeCounting n (the number of primes at most n), the sum runs over k in the interval [5, n],
(k-1)! is the factorial of the natural number k - 1 (k is at least 5 here, so no truncation occurs) and
pi in the exponent is Real.pi.
-/

namespace OMA.S_mo_510652

theorem main : ∀ n : ℕ, 5 < n →
    (Nat.primeCounting n : ℂ) = 2 + ∑ k ∈ Finset.Icc 5 n,
      (Complex.exp (2 * Real.pi * Complex.I * ((k - 1).factorial : ℂ) / k) - 1) /
        (Complex.exp (-2 * Real.pi * Complex.I / k) - 1) := by
  sorry

end OMA.S_mo_510652
