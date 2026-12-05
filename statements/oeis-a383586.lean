import Mathlib

/-!
# A383586: last sums with a prescribed four-vessel pouring diameter

Source: https://oeis.org/A383586 (Karl Desfontaines, December 14, 2025).
Definitions: Jager and Lehtila, arXiv:2504.03039, Definitions 1, 2 and 4(d).
Credit: @hulkholden

A state has four labeled nonnegative integer entries. A legal move doubles
one entry and subtracts its old value from a distinct entry at least as large.
A zero entry already solves the puzzle. The diameter at sum S is the worst
minimum number of moves among all states of sum S; it is not graph diameter
between arbitrary pairs of states.

We translate last sum with diameter d literally: the diameter is exactly d
at the listed sum, and is never exactly d at a larger sum. This is h-prime
in Definition 4(d), extended to d = 0. We do not assume the separate h =
h-prime conjecture discussed in Question 1 of that paper. The source example
for d = 1 is consistent: sums above 3 cannot have diameter zero.
-/

namespace OMA.S_oeis_a383586

abbrev State := Fin 4 → ℕ

def total (a : State) : ℕ := ∑ i, a i

def hasZero (a : State) : Prop := ∃ i, a i = 0

def pour (a b : State) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ a i ≤ a j ∧
    b = Function.update (Function.update a i (2 * a i)) j (a j - a i)

-- Recursive bounded reachability permits stopping as soon as a zero occurs.
def canEmptyWithin : ℕ → State → Prop
  | 0, a => hasZero a
  | d + 1, a => hasZero a ∨ ∃ b, pour a b ∧ canEmptyWithin d b

def diameterAtMost (S d : ℕ) : Prop :=
  ∀ a : State, total a = S → canEmptyWithin d a

-- Exact least uniform bound; no default value for an empty infimum is used.
def hasDiameter (S d : ℕ) : Prop :=
  diameterAtMost S d ∧ ∀ e < d, ¬ diameterAtMost S e

def conjecturedLastSums : List (ℕ × ℕ) :=
  [(0, 3), (1, 9), (2, 19), (3, 39), (4, 86), (5, 204),
   (6, 472), (7, 1180), (8, 2876), (9, 6880), (10, 17496)]

theorem main :
    ∀ p ∈ conjecturedLastSums,
      hasDiameter p.2 p.1 ∧ ∀ S : ℕ, p.2 < S → ¬ hasDiameter S p.1 := by
  sorry

end OMA.S_oeis_a383586
