import Mathlib

/-!
# OEIS A330437: Trajectories of n -> n - 1 + n/gpf(n)

Source: https://oeis.org/A330437
Credit: Sudharsan Rajendiran

A330437(n) (offset 1) is the length of the trajectory of `n` under the map
`n -> n - 1 + n / gpf(n)` (counting `n` and the final fixed point), or 0 if no fixed point is
reached, where `gpf(n)` is the greatest prime factor of `n`. All fixed points besides 1 are primes.
The entry conjectures that all terms are nonzero, i.e., every trajectory eventually reaches a
prime (a second conjecture, that every number appears infinitely many times, is not stated here).
We state: for every `n >= 2` some iterate of the map at `n` is prime.

Conventions: `gpf n = n.primeFactors.sup id`, the greatest prime factor for `n >= 2`. For `n >= 2`
the map sends `n` to a value `>= n` (since `n / gpf n >= 1`), so all iterates stay `>= 2` and the
natural-number subtraction is harmless. For `n = 1` (a fixed point that is not prime) the claim is
not made. The map reproduces the listed data a(1..100) (checked numerically), and the claim holds
for all `2 <= n < 10^5`.
-/

namespace OMA.S_oeis_a330437

/-- The greatest prime factor of `n` (for `n >= 2`). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- The map `n -> n - 1 + n / gpf(n)`. -/
def step (n : ℕ) : ℕ := n - 1 + n / gpf n

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ i : ℕ, (step^[i] n).Prime := by
  sorry

end OMA.S_oeis_a330437
