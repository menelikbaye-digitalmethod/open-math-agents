import Mathlib

/-!
# A348120: runs of 3 consecutive numbers whose powerful part exceeds their powerfree part

Source: https://oeis.org/A348120
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A348120 lists the starts of runs of 3 consecutive numbers whose powerful part is larger than
their powerfree part: 48, 350, 9800, 11374, 31211, ...

Conjecture (recalled in a comment of the entry): there are no runs of 3 consecutive numbers
that are powerful (A001694). If such runs exist, their starts are contained in this sequence.

Formalization notes:
* A positive integer is powerful when every prime dividing it divides it at least twice.
* The statement is the conjecture itself: no three consecutive positive integers are all
  powerful (this is the conjecture of Erdős, Mollin and Walsh).
-/

namespace OMA.S_oeis_a348120

/-- `n` is powerful: `p^2 ∣ n` for every prime `p ∣ n`. -/
def Powerful (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

/-- There are no three consecutive powerful numbers. -/
theorem main : ¬ ∃ n : ℕ, 0 < n ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  sorry

end OMA.S_oeis_a348120
