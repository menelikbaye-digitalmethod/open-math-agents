import Mathlib

/-!
# OEIS A253628: psi(n) mod n, Dedekind psi function

Source: https://oeis.org/A253628
Credit: Sudharsan Rajendiran

A253628(n) = psi(n) mod n, where psi is the Dedekind psi function (A001615),
`psi(n) = n * Product_{p | n} (1 + 1/p)`. The entry notes that the indices of 1 appear to be
given by the primes (see the conjecture in A068494); the direction `a(p) = 1` for primes `p` is
immediate. We state the conjecture: for `n ≥ 1`, `psi(n) mod n = 1` if and only if `n` is prime.

Conventions: `psi n = (n / rad n) * Product_{p | n} (p + 1)` with `rad n = Product_{p | n} p`
(exact division, since `rad n ∣ n`), which equals `n * Product_{p | n} (1 + 1/p)`.
-/

namespace OMA.S_oeis_a253628

/-- The Dedekind psi function A001615. -/
def psi (n : ℕ) : ℕ :=
  n / (∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → (psi n % n = 1 ↔ n.Prime) := by
  sorry

end OMA.S_oeis_a253628
