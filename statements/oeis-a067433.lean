import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate

/-!
# OEIS A067433: termination of the divide-by-three / next-multiple process

Source: https://oeis.org/A067433
Credit: @Witek-ops

The entry's name, example and Mathematica program describe the fixed map
n / 3 when 3 divides n, and 3 * (floor(n / 3) + 1) otherwise, on positive
integers, stopping at 1. This states termination for every positive start.
A start already equal to 1 needs zero iterations.

The complete proof, with a bound of 2*n iterations, is available at
https://github.com/Witek-ops/open-math-agents/blob/487766d5a55ee57f71925e1047adc26795fa3888/independent/ThreeStepTermination.lean
The body below is left for the statement-review workflow.
-/
namespace OMA.S_oeis_a067433

/-- The map used in the title and program of OEIS A067433. -/
def step (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else 3 * (n / 3 + 1)

/-- The trajectory from every positive integer eventually reaches 1. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ t : ℕ, (step^[t]) n = 1 := by
  sorry

end OMA.S_oeis_a067433
