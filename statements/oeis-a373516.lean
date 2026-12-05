import Mathlib

namespace OMA.S_oeis_a373516

/-- The ordered contents of a pair of braces. Each entry is itself a pair of
braces with its own contents. The syntax permits repeated entries. -/
inductive Contents
  | empty
  | cons (entry rest : Contents)

/-- Number of characters inside the outer braces. Each entry contributes its
two braces and its contents, with a comma if another entry follows. -/
def contentsLength : Contents → ℕ
  | .empty => 0
  | .cons entry rest =>
    2 + contentsLength entry + contentsLength rest +
      (match rest with
       | .empty => 0
       | .cons _ _ => 1)

/-- Interpret the syntax as a set, so order and repeated entries do not affect
the value. -/
def value : Contents → ZFSet.{0}
  | .empty => ∅
  | .cons entry rest => insert (value entry) (value rest)

/-- OEIS A373516. Count each distinct set with a representation of exactly
`n` characters, including the outer pair of braces. -/
noncomputable def a (n : ℕ) : ℕ :=
  {s : ZFSet.{0} | ∃ c : Contents, contentsLength c + 2 = n ∧ value c = s}.ncard

/-- The last strict decrease in A373516 occurs between indices 11 and 12. -/
theorem main : a 12 < a 11 ∧ ∀ n : ℕ, 11 < n → a n ≤ a (n + 1) := by
  sorry

end OMA.S_oeis_a373516
