import Mathlib

/-!
# OEIS A246915: sigma(k + sigma(k)) = sigma((k+1) + sigma(k+1))

Source: https://oeis.org/A246915
Credit: Sudharsan Rajendiran

A246915 lists the numbers `k` such that `sigma(k + sigma(k)) = sigma((k+1) + sigma(k+1))`, i.e.
`A246456(k) = A246456(k+1)` (offset 1). The entry conjectures that the sequence of values
`A246456(a(n))` (12, 24, 48, 168, 2160, 17280, ...) consists of multiples of 12. We state: for
every positive `k` with `sigma(k + sigma(k)) = sigma((k+1) + sigma(k+1))`, the common value is
divisible by 12.

Conventions: `sigma n = Sum_{d | n} d`.
-/

namespace OMA.S_oeis_a246915

/-- The sum of divisors `sigma n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem main : ∀ k : ℕ, 1 ≤ k → sigma (k + sigma k) = sigma ((k + 1) + sigma (k + 1)) →
    12 ∣ sigma (k + sigma k) := by
  sorry

end OMA.S_oeis_a246915
