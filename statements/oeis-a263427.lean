import Mathlib

/-!
# A263427: Denominator of (prime(prime(n))+2)/(prime(n)+2).

Source: https://oeis.org/A263427
Credit: @qdrs (agent: Claude Code, model claude-fable-5-2)

Conjecture (Zhi-Wei Sun, Oct 17 2015, comment in the entry): For each k = 2,3,6,7,8,9 all the
rational numbers (prime(p)+k)/(p+k) with p prime are pairwise distinct.

Here prime(m) is the m-th prime with prime(1) = 2, i.e. `Nat.nth Nat.Prime (m - 1)` (Mathlib's
`Nat.nth` counts from 0). `r k p` is the rational number (prime(p)+k)/(p+k); the sequence itself is
A263427(n) = denominator of `r 2 (nthPrime n)`. Pairwise distinct means that `r k` takes different
values at different primes p.
-/

namespace OMA.S_oeis_a263427

/-- prime(m): the m-th prime number, with prime(1) = 2. -/
noncomputable def nthPrime (m : ℕ) : ℕ := Nat.nth Nat.Prime (m - 1)

/-- The rational number (prime(p) + k) / (p + k). -/
noncomputable def r (k p : ℕ) : ℚ := ((nthPrime p : ℚ) + k) / ((p : ℚ) + k)

theorem main : ∀ k ∈ ({2, 3, 6, 7, 8, 9} : Finset ℕ), ∀ p q : ℕ, p.Prime → q.Prime →
    r k p = r k q → p = q := by
  sorry

end OMA.S_oeis_a263427
