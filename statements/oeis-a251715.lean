import Mathlib

/-!
# A251715: Array: A251637(n,k) / prime(n).

Source: https://oeis.org/A251715
Credit: @sobrien032

"conjecture: A098550 is a permutation of the positive integers iff all rows are permutations of the positive integers."

A098550 (the Yellowstone sequence) is indexed from 1 and starts with 1, 2, 3.
For each later term take the least unused positive integer that is coprime to
the immediately preceding term and has gcd greater than 1 with the term two
positions back. Since the first three values are used already, the search
starts at 4. The history list stores the terms in reverse index order. The
value at index 0 and the fallback for an empty candidate set are 0. Index 0
is outside the domain, and an eligible number exists at every greedy step.

A000040(n) is the nth prime, with n = 1 giving 2. A251637(n,k) is the kth
occurrence of a multiple of A000040(n) in A098550, in increasing order of
A098550 index. A251715(n,k) divides that occurrence's value by A000040(n).
The division is exact on the retained indices.

The array example starts both row n and column k at 1. The flattened OEIS
offset is 1,3. The second number marks the first flattened value with absolute
value greater than 1. For a given row, the retained indices, with their
inherited order, represent the column positions. The first retained index is
column 1 and so on. Bijectivity from these indices onto the positive integers
includes that the row has infinitely many entries. A finite row has a finite
set of retained indices, and each repeated value keeps its own occurrence index.

The other comments in A251715 give column identifications and references.
A251637 separately conjectures an equivalence involving the number of rows
containing an integer.
-/

namespace OMA.S_oeis_a251715

/-- A000040(n), indexed from n = 1. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The test for a new Yellowstone term, given the history and its two latest terms. -/
def eligible (terms : List ℕ) (latest previous m : ℕ) : Prop :=
  4 ≤ m ∧ m ∉ terms ∧ Nat.Coprime m latest ∧ 1 < Nat.gcd m previous

open Classical in
/-- The next term after a reverse-ordered history, including the three seed steps. -/
noncomputable def next : List ℕ → ℕ
  | latest :: previous :: third :: older =>
      if h : ∃ m, eligible (latest :: previous :: third :: older) latest previous m then
        Nat.find h
      else 0
  | terms => terms.length + 1

/-- The first n terms of A098550, most recent first. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n + 1 => next (history n) :: history n

/-- A098550(i) for i ≥ 1. -/
noncomputable def yellowstone (i : ℕ) : ℕ := (history i).headD 0

/-- The ordered occurrence indices underlying row n of A251637 and A251715. -/
def rowIndices (n : ℕ) : Set ℕ := {i | 0 < i ∧ prime n ∣ yellowstone i}

/-- The entry of row n at the column corresponding to a retained index i. -/
noncomputable def rowValue (n i : ℕ) : ℕ := yellowstone i / prime n

/-- Yellowstone is a permutation of the positive integers iff every row is one. -/
theorem main :
    Set.BijOn yellowstone (Set.Ioi 0) (Set.Ioi 0) ↔
      ∀ n : ℕ, 0 < n → Set.BijOn (rowValue n) (rowIndices n) (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a251715
