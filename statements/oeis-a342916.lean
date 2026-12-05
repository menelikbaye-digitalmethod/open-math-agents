import Mathlib

/-!
# A342916: a(n) = (1+n) / gcd(1+n, A001615(n)), where A001615 is Dedekind psi, n * Product_{p|n, p prime} (1 + 1/p).

Source: https://oeis.org/A342916
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A342916 (Antti Karttunen, Mar 29 2021): It is
conjectured that a(n) = 1 only when n is a prime

Conventions:
* The sequence has offset 1 (data 2, 1, 1, 5, 1, 7, 1, 3, 5, 11, 1, 13, ...).
* Dedekind psi(n) = n * Product_(p|n) (1 + 1/p) = Product_(p^e || n) p^(e-1)*(p+1) (helper `psi`,
  a product over `Nat.primeFactors n` with exponents `Nat.factorization n p`). a(n) =
  (1+n)/gcd(1+n, psi(n)) equals 1 exactly when n + 1 divides psi(n); the conjecture says this
  happens only for primes n (n >= 1, the offset).
-/

namespace OMA.S_oeis_a342916

/-- Dedekind's psi function. -/
def psi (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

/-- The conjecture recorded in A342916. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n + 1 ∣ psi n → n.Prime := by
  sorry

end OMA.S_oeis_a342916
