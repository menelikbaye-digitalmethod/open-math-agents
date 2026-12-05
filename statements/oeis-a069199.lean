import Mathlib

/-!
# A069199: Divergence of Collatz-Fibonacci sequence with a(1) = 1, a(2) = 7

Source: https://oeis.org/A069199
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A069199: a(1)=1, a(2)=7, a(n+2)=(a(n+1)+a(n))/3 if 3 | (a(n+1)+a(n));
else (a(n+1)+a(n))/2 if 2 | (a(n+1)+a(n)); else a(n+1)+a(n).

Statement:
A Collatz-Fibonacci mixture. Conjecture: if a(1)=1 and a(2)=m different from 2 or 5,
the sequence diverges to infinity (in particular for a(2)=7).
-/

namespace OMA.S_oeis_a069199

/-- Collatz-Fibonacci step on the sum `s = a(n+1) + a(n)`. -/
def step (s : ℕ) : ℕ :=
  if 3 ∣ s then s / 3
  else if 2 ∣ s then s / 2
  else s

/-- `A069199` (1-indexed: `a 1 = 1`, `a 2 = 7`). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | n + 3 => step (a (n + 2) + a (n + 1))

theorem main :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a069199
