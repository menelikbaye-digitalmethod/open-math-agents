import Mathlib

/-!
# A321616: primes p = k^2 + (k-1)^2 with k^p - (k-1)^p prime

Source: https://oeis.org/A321616
Credit: @jarrettbranch

A321616 lists the primes `p = k^2 + (k-1)^2` such that `k^p - (k-1)^p` is prime:
`5, 61, 113, 1741`. The entry records: *Conjecture: generally, these are primes p = a^2 + b^2 with
a > b > 0 such that (a^p - b^p)/(a-b) is prime, so must be a-b = 1.*

Conventions:
* `main` states the conjecture: if `p = a^2 + b^2` is prime with `a > b > 0` and
  `(a^p - b^p)/(a - b)` is prime, then `a - b = 1`. The division is exact since `a - b ∣ a^p - b^p`.
-/

namespace OMA.S_oeis_a321616

/-- The conjecture recorded in OEIS A321616: for a prime `p = a^2 + b^2` with `a > b > 0`, if
`(a^p - b^p)/(a - b)` is prime then `a - b = 1`. -/
theorem main : ∀ p a b : ℕ, p.Prime → b < a → 0 < b → p = a ^ 2 + b ^ 2 →
    ((a ^ p - b ^ p) / (a - b)).Prime → a - b = 1 := by
  sorry

end OMA.S_oeis_a321616
