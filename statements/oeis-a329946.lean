import Mathlib

/-!
# A329946: Infinitely many primes outside a triangular-difference set

Source: https://oeis.org/A329946

The entry defines a prime `p` to be reachable if there are integers `u >= v >= 1` such that

`p = u * (u + 1) / 2 - v * (v - 3) / 2`.

The conjecture is that infinitely many primes are not reachable.

## Formalization choices

* The sequence consists of the unreachable primes.
* To avoid division and truncated subtraction, the defining equation is multiplied by two and
  evaluated in `ℤ`.
-/

namespace OMA.S_oeis_a329946

/-- A prime `p` is reachable from some `u >= v >= 1` by the triangular-difference formula. -/
def Reachable (p : ℕ) : Prop :=
  ∃ u v : ℕ, 1 ≤ v ∧ v ≤ u ∧
    2 * (p : ℤ) = (u : ℤ) * ((u : ℤ) + 1) - (v : ℤ) * ((v : ℤ) - 3)

/-- The conjecture recorded in A329946. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ ¬ Reachable p} := by
  sorry

end OMA.S_oeis_a329946
