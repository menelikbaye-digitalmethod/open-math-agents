import Mathlib

/-!
# Even and odd Dyck paths: the sequence a_n = E_n - O_n for small n

A Dyck path from (0,0) to (2n-2,0) is a list of 2n-2 up/down steps (true = up) whose
partial heights are all nonnegative and whose final height is 0. Its height is the maximal
partial height. E_n (resp. O_n) counts such paths of even (resp. odd) height, and
a_n = E_n - O_n.

This formalizes only a finite part of the question: the explicit values
a_1, ..., a_7 = 1, -1, 0, 1, 2, 2, -2 (so a_3 = 0, but a_n is nonzero for
4 <= n <= 7, positive for n = 4, 5, 6 and negative for n = 7). The infinitude
questions and the bound in Question 2 are not formalized.

Source: https://mathoverflow.net/questions/448396

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_448396

/-- All lists of `Bool` steps (true = up, false = down) of length `n`. -/
def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap (fun l => [true :: l, false :: l])

/-- Heights after each prefix, starting at height 0. -/
def heights (l : List Bool) : List ℤ :=
  l.scanl (fun h b => if b then h + 1 else h - 1) 0

/-- A Dyck path: all heights nonnegative and the final height is 0. -/
def isDyck (l : List Bool) : Bool :=
  (heights l).all (fun h => decide (0 ≤ h)) && decide ((heights l).getLast? = some 0)

/-- Height of a path: the maximal partial height. -/
def height (l : List Bool) : ℤ := (heights l).foldr max 0

/-- Number of Dyck paths from (0,0) to (2n-2,0) of even height. -/
def E (n : ℕ) : ℕ :=
  ((allLists (2 * n - 2)).filter (fun l => isDyck l && decide (Even (height l)))).length

/-- Number of Dyck paths from (0,0) to (2n-2,0) of odd height. -/
def O (n : ℕ) : ℕ :=
  ((allLists (2 * n - 2)).filter (fun l => isDyck l && decide (¬ Even (height l)))).length

/-- The sequence a_n = E_n - O_n. -/
def a (n : ℕ) : ℤ := (E n : ℤ) - (O n : ℤ)

theorem main : a 1 = 1 ∧ a 2 = -1 ∧ a 3 = 0 ∧ a 4 = 1 ∧ a 5 = 2 ∧ a 6 = 2 ∧
    a 7 = -2 := by sorry

end OMA.S_mo_448396
