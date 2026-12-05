import Mathlib

/-!
# OEIS A202063: position of first appearance of the n-th prime in A071216

Source: https://oeis.org/A202063
Credit: @max-otc

Claim (conjectured, Michel Marcus, Jul 2017): for all n ≥ 1, a(n) = primepi(A188815(n)).
Here a(n) is the least k ≥ 1 with A071216(k) = prime(n), and A188815(n) is the least prime p
such that prime(n) divides p + nextprime(p). Offsets are 1. Both minima are taken with sInf,
so a missing value would be 0; the claim is the equality as stated.
-/

namespace OMA.S_oeis_a202063

/-- The n-th prime, with prime 1 = 2 (for n ≥ 1). -/
noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A071216(n): the largest prime factor of prime(n) + prime(n+1). -/
noncomputable def A071216 (n : ℕ) : ℕ := (primeAt n + primeAt (n + 1)).primeFactors.sup id

/-- A202063(n): the position of the first appearance of prime(n) in A071216. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ A071216 k = primeAt n}

/-- A188815(n): the least prime p such that prime(n) divides p + nextprime(p).
The next prime after p is `Nat.nth Nat.Prime (Nat.primeCounting p)`. -/
noncomputable def A188815 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ primeAt n ∣ p + Nat.nth Nat.Prime (Nat.primeCounting p)}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = Nat.primeCounting (A188815 n) := by
  sorry

end OMA.S_oeis_a202063
