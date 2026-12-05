import Mathlib

/-!
# A248573: An irregular triangle giving the Collatz-Terras tree.

Source: https://oeis.org/A248573
Credit: @sobrien032

"The Collatz conjecture is true if and only if all odd numbers appear in this sequence."

The Collatz conjecture means that every positive natural number reaches 1 after finitely many
ordinary Collatz steps, allowing zero steps. An ordinary step halves an even input and sends an
odd input x to 3*x+1. The Collatz-Terras shortcut used by the tree also halves that odd output.

Use the ordered rows CT(l,m) of the definition, example and programs. The rows at l = 0, 1, 2
are [1], [2], [4]. The reference to CT(2,1) = 1 describes the excluded return to the root.
From l = 3 on, replace each x of the preceding row, in order, by [(2*x-1)/3, 2*x] when x is
2 modulo 3, and by [2*x] otherwise. In the first case, 2*x-1 is positive and divisible by 3.

The flattened sequence starts at index 0, as in %O 0,2, by reading rows in increasing l and
columns left to right from m = 1. The second offset component records that the second term is
the first with absolute value greater than 1. Appearance in the flattened sequence means
membership in some finite ordered row. Each row is nonempty because every entry contributes
its double to each recursively generated next row. Odd natural numbers are precisely the
positive odd integers intended here. This entry contains no separate conjecture.
-/

namespace OMA.S_oeis_a248573

/-- An ordinary Collatz step. -/
def collatzStep (x : ℕ) : ℕ :=
  if Even x then x / 2 else 3 * x + 1

/-- The usual Collatz conjecture for positive starting values. -/
def Collatz : Prop :=
  ∀ x : ℕ, 0 < x → ∃ k : ℕ, collatzStep^[k] x = 1

/-- The labels replacing x, in their order within the next row. -/
def children (x : ℕ) : List ℕ :=
  if x % 3 = 2 then [(2 * x - 1) / 3, 2 * x] else [2 * x]

/-- Row l of the triangle, with its entries in column order. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [4]
  | l + 3 => (row (l + 2)).flatMap children

/-- The conjecture from the entry. -/
theorem main : Collatz ↔ ∀ x : ℕ, Odd x → ∃ l : ℕ, x ∈ row l := by
  sorry

end OMA.S_oeis_a248573
