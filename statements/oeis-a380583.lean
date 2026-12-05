import Mathlib

/-!
# A380583: a(n) = [x^n] G(x)^n, where G(x) = Product_{k >= 1} ((1 + x^(2*k))/(1 - x^k))^(k^2).

Source: https://oeis.org/A380583
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A380583 (Peter Bala, Jan 27 2025), first conjecture: We
conjecture that a(p) == 1 (mod p^3) for all primes p >= 7.

Conventions:
* The sequence has offset 0 (data 1, 1, 13, 82, 665, 5026, 40180, 319677, 2583401, 20965150,
  171276238, 1405008925, ...).
* a(n) = [x^n] G(x)^n with G(x) = Product_(k >= 1) ((1 + x^(2k))/(1 - x^k))^(k^2). Only the
  coefficients of x^0, ..., x^n of G matter, so G is replaced by the polynomial `g n` over ℕ, the
  product over k = 1..n of the factors (factors with k > n are 1 + O(x^(n+1))). The geometric
  series 1/(1 - x^k) is truncated to Sum_(j=0..n) x^(kj). Then a(n) is `((g n) ^ n).coeff n`
  (helper `a`), and the congruence is `Nat.ModEq` modulo p^3.
* Only the first conjecture (on a(p)) is formalized; the general supercongruences are a separate
  claim.
-/

namespace OMA.S_oeis_a380583

open Polynomial in
/-- The truncation of G(x) relevant for the coefficient of x^n in G(x)^n. -/
noncomputable def g (n : ℕ) : ℕ[X] :=
  ∏ k ∈ Finset.Icc 1 n, ((1 + X ^ (2 * k)) * ∑ j ∈ Finset.range (n + 1), X ^ (k * j)) ^ (k ^ 2)

/-- a(n) = [x^n] G(x)^n. -/
noncomputable def a (n : ℕ) : ℕ := ((g n) ^ n).coeff n

/-- The conjecture recorded in A380583. -/
theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p → a p ≡ 1 [MOD p ^ 3] := by
  sorry

end OMA.S_oeis_a380583
