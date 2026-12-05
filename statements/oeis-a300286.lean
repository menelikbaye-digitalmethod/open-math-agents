import Mathlib

/-!
# OEIS A300286

[Source](https://oeis.org/A300286)

The comments propose a generalized Syracuse map with prime parameter `p`. Even inputs
are halved, odd primes are sent to `p * x + 1`, and all other odd inputs are sent to
`3 * x + 1`. The displayed sequence studies `p = 67`. The conjecture in the comments
is that for every prime parameter, every orbit from a positive odd input eventually cycles.
-/

namespace OMA.S_oeis_a300286

/-- One step of the generalized Syracuse map. -/
def step (p x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else if x.Prime then p * x + 1 else 3 * x + 1

/-- Positive odd starting values eventually yield a repeated term for every prime parameter. -/
theorem main :
    ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      ∃ i j : ℕ, i < j ∧ (step p)^[i] (2 * n + 1) = (step p)^[j] (2 * n + 1) := by
  sorry

end OMA.S_oeis_a300286
