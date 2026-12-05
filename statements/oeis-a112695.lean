import Mathlib

/-!
# A112695: termination of the Collatz iteration

Source: https://oeis.org/A112695

A112695 counts the number of iterations of the Collatz map needed to reach
the conjectured cycle `4, 2, 1`.  The statement below formalizes termination
of that iteration for every positive starting value.
-/

namespace OMA.S_oeis_a112695

/-- The Collatz map: halve an even number, and send an odd number `n` to `3n+1`. -/
def collatz (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- The values in the conjectured terminal Collatz cycle. -/
def IsInCollatzCycle (n : ℕ) : Prop :=
  n = 4 ∨ n = 2 ∨ n = 1

/-- Every positive integer eventually reaches the cycle `4, 2, 1` under
iteration of the Collatz map. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, IsInCollatzCycle (Nat.iterate collatz k n) := by
  sorry

end OMA.S_oeis_a112695
