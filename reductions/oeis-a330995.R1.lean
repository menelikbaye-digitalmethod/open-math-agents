import OMAStatements.S_oeis_a330995
import Mathlib

/-!
Reduction of A330995 into a finite verification plus a genuinely general statement.

The conjecture says that `a n = 1` only for `n = 0, 1, 2, 7`, where `a n` is the reduced
denominator of `P n / Q n` (partitions over strict partitions).  The finite range `n ≤ 30` is
decidable; the content of the problem is that no larger `n` ever has `Q n ∣ P n`.
-/

open OMA.S_oeis_a330995

namespace OMA.R_oeis_a330995_R1

/-- The finitely many small cases: for `n ≤ 30` the claimed equivalence holds. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 30 → (a n = 1 ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 7)

/-- The general case: every `n > 30` has `a n ≠ 1`, i.e. `Q n` does not divide `P n`. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → a n ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330995.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 30
  · exact h1 n hn
  · have hlt : 30 < n := Nat.lt_of_not_le hn
    constructor
    · intro h
      exact absurd h (h2 n hlt)
    · intro h
      rcases h with h | h | h | h <;> omega

end OMA.R_oeis_a330995_R1
