import OMAStatements.S_oeis_a253241

/-!
# Reduction oeis-a253241.R1

A253241 states, in base 12, that repeatedly adding the digit reversal starting
from 237 never reaches a palindrome (the starting value included as step 0).
This is a Lychrel-type conjecture, so it is split into a bounded computational
part and the remaining general tail.

`H1` covers the first 26 iterates, which can be settled by direct computation;
`H2` is the same impossibility for every later index.
-/

namespace OMA.R_oeis_a253241_R1

open OMA.S_oeis_a253241

/-- Direct verification for the iterates with index at most 25. -/
def H1 : Prop := ∀ k : ℕ, k ≤ 25 → step^[k] 237 ≠ reverseDigits (step^[k] 237)

/-- The remaining open tail: no later iterate is a base-12 palindrome. -/
def H2 : Prop := ∀ k : ℕ, 25 < k → step^[k] 237 ≠ reverseDigits (step^[k] 237)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253241.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 25
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_oeis_a253241_R1
