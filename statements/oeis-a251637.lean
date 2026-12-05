import Mathlib

/-!
# A251637: Square array read by antidiagonals containing in row n the multiples of prime(n) in A098550 in order of appearance.

Source: https://oeis.org/A251637
Credit: @sobrien032

"conjecture: A098550 is a permutation of the positive integers iff A001221(n) = number of rows containing n."

A098550 is the Yellowstone sequence (offset 1,2). Its first three terms are 1, 2, 3.
Each later term is the least unused positive integer with gcd greater than 1 with the
term two places back and gcd 1 with the preceding term. The recursion stores each
prefix in reverse order, so its latest terms are at list positions 0 and 1. The
defaults in the recursive definitions totalize them in Lean. The positive-index
recursion always has an eligible next term, as shown in the proof.

A251637 has offset 1,1 and uses row and column indices starting at 1. Row r filters
A098550 in increasing occurrence-index order for multiples of the r-th prime
(A000040, with prime 1 = 2). We represent that ordered row by its set of A098550
indices with their inherited order. Its image gives the values that occur in
the row. Reading the rows by antidiagonals enumerates the cells and does not
change which rows contain a given value.

A001221 (offset 1,6) counts distinct prime divisors, with A001221(1) = 0.
The free n on the right of the conjecture ranges over all positive integers.
Each containing row is counted once. Permutation means a bijection from
positive indices to positive values. Zero is outside the index and value ranges.
No other conjecture is labeled as such in this entry.
-/

namespace OMA.S_oeis_a251637

/-- The r-th prime, with the first prime indexed by 1. -/
noncomputable def prime (r : ℕ) : ℕ := Nat.nth Nat.Prime (r - 1)

/-- The greedy test on the already chosen prefix, stored most recent term first. -/
def eligible (prev : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ prev ∧
    1 < Nat.gcd m (prev[1]?.getD 1) ∧ Nat.Coprime m (prev[0]?.getD 1)

open Classical in
/-- The least eligible term. The fallback is unreachable on prefixes of length at least three. -/
noncomputable def nextTerm (prev : List ℕ) : ℕ :=
  if h : ∃ m, eligible prev m then Nat.find h else 0

/-- The reverse list of the first n terms of A098550. -/
noncomputable def yellowstonePrefix : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let prev := yellowstonePrefix n
    (if n + 1 ≤ 3 then n + 1 else nextTerm prev) :: prev

/-- A098550(n) for positive indices n. -/
noncomputable def a098550 (n : ℕ) : ℕ := (yellowstonePrefix n).headD 0

/-- The occurrence indices of row r, ordered by the usual order on positive indices. -/
def rowIndices (r : ℕ) : Set ℕ :=
  {i | 1 ≤ i ∧ prime r ∣ a098550 i}

/-- The values appearing in row r. -/
def rowValues (r : ℕ) : Set ℕ := a098550 '' rowIndices r

/-- The set of positive row indices whose rows contain n. -/
def rowsContaining (n : ℕ) : Set ℕ :=
  {r | 1 ≤ r ∧ n ∈ rowValues r}

/-- A098550 is a permutation iff every positive n occurs in A001221(n) distinct rows. -/
theorem main :
    Set.BijOn a098550 (Set.Ioi 0) (Set.Ioi 0) ↔
      ∀ n : ℕ, 1 ≤ n → ↑(ArithmeticFunction.cardDistinctFactors n) = (rowsContaining n).encard := by
  sorry

end OMA.S_oeis_a251637
