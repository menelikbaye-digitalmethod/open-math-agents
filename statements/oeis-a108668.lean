import Mathlib

namespace OMA.S_oeis_a108668

def decimal (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

def begins (n : ℕ) : ℕ :=
  ((List.range n).map fun m => (decimal m).length).sum

/-- A prefix through integer i contains the digit at raw position i.
The remainder simply restricts the looked-up value to a decimal digit. -/
def digit (i : ℕ) : ℕ :=
  ((((List.range (i+1)).flatMap decimal)[i]?).getD 0) % 10

/-- Raw offset of the digit to erase. The window includes enough extra
positions to skip every previously erased digit. -/
def eraseAt (deleted : Finset ℕ) (i : ℕ) : ℕ :=
  let d := digit i
  let ahead := List.range' (i + 1) (d + 1) ++
    List.range' (i + d + 2) deleted.card
  ((ahead.filter fun j => j ∉ deleted)[d]?).getD (i + 1)

def erasures : ℕ → Finset ℕ
  | 0 => ∅
  | i + 1 =>
    let deleted := erasures i
    if i ∈ deleted then deleted else insert (eraseAt deleted i) deleted

def eventuallyErased (i : ℕ) : Prop := ∃ t, i ∈ erasures t

/-- An untouched integer block with an erased digit on either side.
The first block has no digit to its left. -/
def survivor (n : ℕ) : Prop :=
  (∀ i, begins n ≤ i → i < begins n + (decimal n).length → ¬ eventuallyErased i) ∧
  (begins n = 0 ∨ eventuallyErased (begins n - 1)) ∧
  eventuallyErased (begins n + (decimal n).length)

/-- The set of integers surviving Champernowne self-erasure is finite. -/
theorem main : {n : ℕ | survivor n}.Finite := by
  sorry

end OMA.S_oeis_a108668
