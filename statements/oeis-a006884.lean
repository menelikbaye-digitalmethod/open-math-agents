import Mathlib

/-!
# A006884: In the '3x+1' problem, these starting value set new records for highest point of trajectory before reaching 1.

Source: https://oeis.org/A006884
Credit: @Cameron-Lyons

The comments of A006884 carry one conjecture:

*The 3x + 1 problem is also sometimes referred to as the Collatz Conjecture.* (Harvey P. Dale)

The sequence itself is defined through trajectories *before reaching 1*, so the conjecture the
entry refers to is the Collatz conjecture: starting from any positive integer and repeatedly
halving even numbers and sending odd `x` to `3x + 1` (the next comment: both the 3x+1 steps and
the halving steps are counted), one eventually reaches 1.

`collatz` is that map; `main` says every `n ≥ 1` reaches 1 after finitely many steps.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a006884

/-- One step of the 3x+1 map: halve an even number, send an odd `x` to `3x + 1`. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatz^[k] n = 1 := by
  sorry

end OMA.S_oeis_a006884
