import Mathlib

/-!
# A350523: prime numbers p such that K(p) = 0! + 1! + ... + (p-1)! ≡ -2 (mod p)

Source: https://oeis.org/A350523
Credit: @jarrettbranch

A350523 lists the primes `p` with `K(p) = 0! + 1! + ... + (p-1)! ≡ -2 (mod p)`:
`2, 3, 23, 67, 227, 10331`. The entry records: *The Kurepa Conjecture says that K(p) is nonzero in
F_p, the finite field with p elements.*

Conventions:
* `K(p)` is Kurepa's left factorial `!p = ∑_{k < p} k!`.
* For `p = 2`, `K(2) = 0! + 1! = 2` is zero in `F_2`. Kurepa's conjecture (`gcd(!n, n!) = 2` for
  `n ≥ 2`) is equivalent to `p ∤ !p` for every odd prime `p`, so `main` states it for odd primes.
-/

namespace OMA.S_oeis_a350523

/-- Kurepa's left factorial `K(p) = 0! + 1! + ... + (p-1)!`. -/
def leftFactorial (p : ℕ) : ℕ := ∑ k ∈ Finset.range p, k.factorial

/-- The Kurepa conjecture, as recorded in OEIS A350523: `K(p)` is nonzero modulo every odd
prime `p`. -/
theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ p ∣ leftFactorial p := by
  sorry

end OMA.S_oeis_a350523
