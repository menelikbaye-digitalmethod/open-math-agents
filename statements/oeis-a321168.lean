import Mathlib

/-!
# OEIS A321168: maximum number of squarefree conjugates of a ternary word of length n

Source: https://oeis.org/A321168
Credit: @max-otc

Claim: a(n) = n for all n ≥ 18, where a(n) is the maximum, over ternary words of length n,
of the number of squarefree conjugates (cyclic shifts).
Conventions: offset 1; words are lists over Fin 3; conjugates are counted as the rotation
amounts i < n whose rotation is squarefree. A periodic word contains a square, so counting
rotations equals counting distinct conjugates.
-/

namespace OMA.S_oeis_a321168

/-- A word is squarefree if it has no infix of the form XX with X nonempty. -/
def IsSqFree (l : List (Fin 3)) : Prop :=
  ∀ x : List (Fin 3), x ≠ [] → ¬ List.IsInfix (x ++ x) l

/-- Number of rotation amounts i < n for which the rotation of w by i is squarefree. -/
noncomputable def cnt (n : ℕ) (w : List (Fin 3)) : ℕ :=
  {i : ℕ | i < n ∧ IsSqFree (w.rotate i)}.ncard

/-- a(n): maximum over ternary words of length n of the number of squarefree conjugates. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ w : List (Fin 3), w.length = n ∧ k = cnt n w}

theorem main : ∀ n : ℕ, 18 ≤ n → a n = n := by
  sorry

end OMA.S_oeis_a321168
