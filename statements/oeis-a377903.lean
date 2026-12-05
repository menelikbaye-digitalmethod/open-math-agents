import Mathlib

/-!
# A377903, indices of records in A302656

Sources: https://oeis.org/A377903, https://oeis.org/A377904 and https://oeis.org/A302656.
The digit-stream construction of A302656 is due to Éric Angelini and Hans Havermann.
The record-index conjecture is from N. J. A. Sloane's A377903.
Credit: @coulterj
-/

namespace OMA.S_oeis_a377903

/-- Decimal digits in reading order. Only positive numbers enter either stream. -/
def decimal (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- Append a new positive term if both decimal streams still match. Any unmatched
suffix must start with a nonzero digit, since it begins the next digit sum. -/
def canAppend (xs : List ℕ) (x : ℕ) : Bool :=
  let ys := xs ++ [x]
  let terms := ys.flatMap decimal
  let sums := ys.flatMap (fun y => decimal (decimal y).sum)
  decide (0 < x) && !(xs.contains x) && sums.isPrefixOf terms &&
    (terms.drop sums.length).head? != some 0

/-- The first n terms of A302656, always taking the least admissible extension. -/
noncomputable def firstTerms : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let xs := firstTerms n
    xs ++ [sInf {x : ℕ | canAppend xs x}]

/-- One-based indexing, as in A302656. -/
noncomputable def term (i : ℕ) : ℕ := (firstTerms i).getLastD 0

def IsRecord (i : ℕ) : Prop :=
  0 < i ∧ ∀ j, 0 < j → j < i → term j < term i

/-- A377904(k) is the position of this value in A302656, or -1 if absent. -/
def spike (k : ℕ) : ℕ := 2 * 10 ^ ((10 ^ k - 1) / 9) - 1

/-- For n ≥ 11 the nth record position equals A377904(n-9). Asking for
the record position with this value also requires that the spike occurs. -/
theorem main :
    ∀ n : ℕ, 11 ≤ n → ∃ i : ℕ, IsRecord i ∧
      {j : ℕ | j ≤ i ∧ IsRecord j}.ncard = n ∧ term i = spike (n - 9) := by
  sorry

end OMA.S_oeis_a377903
