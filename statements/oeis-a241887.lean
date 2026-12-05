import Mathlib

/-!
# A241887: Smallest m such that A065806(m) = n

Source: https://oeis.org/A241887
Credit: @trnorga

A241887 is the inverse of the pseudo-random sequence A065806: `a(n)` is the smallest `m` with
`A065806(m) = n`, and the entry (offset 2) records the conjecture, stated in A065806, that
**every integer greater than 1 occurs in A065806** -- that is, the inverse is defined at every
`n > 1`, and no integer `> 1` is missing from the range.

A065806 is defined by Klaus Strassburger (Nov 21 2001) as follows. Start with the array
`b(x) = x` for every `x : ℤ`. For `i = 0, 1, 2, ...` put `j = b(i) - b(i - 1)`, output
`a(i + 1) = j + 1` (the sequence is 1-indexed, offset 1), and then swap the entries `b(i)` and
`b(j)`. The first terms are `2, 0, 4, 0, 5, 2, 8, 0, 7, 3, 8, 10, 10, 3, 6, 17, 0, 12, ...`, and
the values `2, 3, 4, 5, 6, 7, 8, 9, 10, ...` are hit at indices `1, 10, 3, 5, 15, 9, 7, 97, 12,
280, ...`, which is exactly A241887.

The entry lists this occurrence statement together with the companion facts that
`A065806(A241887(n)) = n` and `A065806(m) ≠ n` for `m < A241887(n)`, which hold by construction.
The claim formalized below is the occurrence statement alone; the further conjectures of A065806
(`-1 < a(n) < n + 2`, `a(n) = n + 1 → a(n + 1) = 0`, and the uniform distribution of
`(a(n) + 1) / (n + 3)`) are not part of this problem.
-/

namespace OMA.S_oeis_a241887

/-- The array state `b : ℤ → ℤ` before the step that outputs `a(i + 1)`: it starts as the
identity, and step `i` swaps the entries at the indices `i` and `j = b(i) - b(i - 1)`. -/
def state : ℕ → (ℤ → ℤ)
  | 0 => id
  | i + 1 =>
      let b := state i
      let j := b (i : ℤ) - b ((i : ℤ) - 1)
      fun x =>
        if x = (i : ℤ) then b j
        else if x = j then b (i : ℤ)
        else b x

/-- `A065806(n)` for `n ≥ 1` (the entry has offset 1). -/
def a (n : ℕ) : ℤ :=
  let i : ℕ := n - 1
  let b := state i
  b (i : ℤ) - b ((i : ℤ) - 1) + 1

/-- Every integer greater than 1 occurs in A065806, i.e. A241887 is defined at every `n > 1`. -/
theorem main : ∀ k : ℤ, 1 < k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a241887
