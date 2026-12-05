import Mathlib

/-!
# A083368: a(n) is the position of the highest one in A003754(n).

Source: https://oeis.org/A083368
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A083368 by Gus Wiseman, Jul 24 2025:
Conjecture: To obtain this sequence, start with A245563 (maximal run lengths of binary indices),
then remove empty and duplicate rows (giving A385817), then take the first term of each remaining
row.

Conventions:
* A083368 has offset 1 (data: 1, 2, 1, 3, 2, 1, 4, 1, 3, 2, 1, 5, 2, 1, 4, 1, 3, 2, 1, 6, ...).
* A003754 lists the natural numbers with no adjacent `0`s in their binary expansion
  (0, 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, ...). Here `a003754 k = Nat.nth IsA003754 k` is
  0-indexed (`a003754 0 = 0`, `a003754 1 = 1`, `a003754 2 = 2`, `a003754 3 = 3`, `a003754 4 = 5`).
* As clarified by the previous name and example in A083368 (`27 is represented 110111, 28 is
  111010; the fourth position changes, so a(28) = 4`), for `n >= 1`, `a n` is the highest 1-based
  bit position that changes from `a003754 (n - 1)` to `a003754 n`, i.e.,
  `Nat.log 2 (a003754 (n - 1) ^^^ a003754 n) + 1`. (The Jul 27 2025 shortened OEIS title omits
  the difference/XOR; the XOR formula matches the OEIS data and Haskell program.)
* Row `m` of A245563 (`a245563Row m`) lists the lengths of maximal runs of consecutive 1-bits in
  the reversed (LSB-first) binary expansion `Nat.digits 2 m` (for `m = 0`, the empty list `[]`).
* Removing empty and duplicate rows from `m = 0, 1, 2, ...` keeps exactly those `m` satisfying
  `IsFirstNonEmptyRow m`: `a245563Row m ≠ []` and no `k < m` has the same row. The n-th remaining
  row (for `n >= 1`, 1-indexed) is `a245563Row (Nat.nth IsFirstNonEmptyRow (n - 1))`, and its first
  term is `.headD 0`.
* Note: the variations listed after `Some variations:` in Gus Wiseman's comment (about A200648,
  A200650, and A385892) are separate sequences and are not included in `main`.
-/

namespace OMA.S_oeis_a083368

/-- True iff the list of binary digits contains no two adjacent zeros. -/
def hasNoAdjZerosList : List ℕ → Bool
  | 0 :: 0 :: _ => false
  | _ :: t => hasNoAdjZerosList t
  | [] => true

/-- Membership in A003754: natural numbers with no adjacent 0s in binary expansion. -/
def IsA003754 (m : ℕ) : Prop :=
  hasNoAdjZerosList (Nat.digits 2 m) = true

/-- The k-th term of A003754, 0-indexed (`a003754 0 = 0`, `a003754 1 = 1`, `a003754 4 = 5`). -/
noncomputable def a003754 (k : ℕ) : ℕ :=
  Nat.nth IsA003754 k

/-- A083368(n): highest 1-based bit position changing between A003754(n - 1) and A003754(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.log 2 (a003754 (n - 1) ^^^ a003754 n) + 1

/-- Helper collecting maximal run lengths of 1s in a list of bits. -/
def runLengthsAux : List ℕ → ℕ → List ℕ
  | [], 0 => []
  | [], c + 1 => [c + 1]
  | 1 :: t, c => runLengthsAux t (c + 1)
  | _ :: t, 0 => runLengthsAux t 0
  | _ :: t, c + 1 => (c + 1) :: runLengthsAux t 0

/-- Row m of A245563: maximal run lengths of binary indices of m (`[]` for `m = 0`). -/
def a245563Row (m : ℕ) : List ℕ :=
  runLengthsAux (Nat.digits 2 m) 0

/-- `m` is the first appearance of a non-empty row in A245563 (giving non-empty rows of A385817). -/
def IsFirstNonEmptyRow (m : ℕ) : Prop :=
  a245563Row m ≠ [] ∧ ∀ k < m, a245563Row k ≠ a245563Row m

/-- First term of the n-th non-empty row of A385817 (for n >= 1). -/
noncomputable def a385817First (n : ℕ) : ℕ :=
  (a245563Row (Nat.nth IsFirstNonEmptyRow (n - 1))).headD 0

/-- The conjecture recorded in A083368: A083368(n) is the first term of the n-th non-empty row of A385817. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = a385817First n := by
  sorry

end OMA.S_oeis_a083368
