import Mathlib

/-!
# A380581: a(n) = [x^n] G(x)^n, where G(x) = Product_{k >= 1} 1/(1 - x^k)^(k^4) is the g.f. of A023873.

Source: https://oeis.org/A380581
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A380581 (Peter Bala, Jan 27 2025), first conjecture: We
conjecture that a(p) == 1 (mod p^3) for all primes p >= 5 (checked up to p = 61).

Conventions:
* The sequence has offset 0 (data 1, 1, 35, 397, 5075, 67126, 897911, 12144945, 165880531,
  2280262825, 31522512910, 437730330357, ...).
* a(n) = [x^n] G(x)^n with G(x) = Product_(k >= 1) 1/(1 - x^k)^(k^4). Only the coefficients of
  x^0, ..., x^n of G matter, so G is replaced by the polynomial `g n` over ℕ, the product over k =
  1..n of the factors (factors with k > n are 1 + O(x^(n+1))). The geometric series 1/(1 - x^k) is
  truncated to Sum_(j=0..n) x^(kj). Then a(n) is `((g n) ^ n).coeff n` (helper `a`), and the
  congruence is `Nat.ModEq` modulo p^3.
* Only the first conjecture (on a(p)) is formalized; the general supercongruences are a separate
  claim.
-/

namespace OMA.S_oeis_a380581

open Polynomial in
/-- The truncation of G(x) relevant for the coefficient of x^n in G(x)^n. -/
noncomputable def g (n : ℕ) : ℕ[X] :=
  ∏ k ∈ Finset.Icc 1 n, (∑ j ∈ Finset.range (n + 1), X ^ (k * j)) ^ (k ^ 4)

/-- a(n) = [x^n] G(x)^n. -/
noncomputable def a (n : ℕ) : ℕ := ((g n) ^ n).coeff n

/-- The conjecture recorded in A380581. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → a p ≡ 1 [MOD p ^ 3] := by
  sorry

end OMA.S_oeis_a380581
