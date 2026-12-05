import Mathlib

/-!
# OEIS A174583: a(k) is the least n such that the concatenation (n-k)'n is prime

Source: https://oeis.org/A174583
Credit: @max-otc

Conjecture: a(k) = a(k+1) for infinitely many k.
Conventions: offset 0, k ≥ 0. The concatenation of (n-k) and n is 10^(number of digits of n) * (n-k) + n, with n > k so that n-k ≥ 1.
-/

namespace OMA.S_oeis_a174583

/-- a k is the least n > k such that the decimal concatenation of (n-k) and n is prime. -/
noncomputable def a (k : ℕ) : ℕ :=
  sInf {n : ℕ | k < n ∧ Nat.Prime ((n - k) * 10 ^ (Nat.digits 10 n).length + n)}

theorem main : Set.Infinite {k : ℕ | a k = a (k + 1)} := by
  sorry

end OMA.S_oeis_a174583
