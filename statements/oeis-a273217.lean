import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A273217: Infinitely many starts of a fixed prime ten-tuple

Source: https://oeis.org/A273217 (José Hernández)
Credit: @Alienchisel

The prime k-tuples conjecture predicts that infinitely many starting
values yield primes at all ten offsets listed in the entry.
-/

namespace OMA.S_oeis_a273217

/-- The offsets from the first prime of the tuple. -/
def offsets : Finset ℕ :=
  {0, 4, 6, 10, 16, 18, 24, 28, 30, 34}

theorem main : Set.Infinite {p : ℕ | ∀ d ∈ offsets, (p + d).Prime} := by
  sorry

end OMA.S_oeis_a273217
