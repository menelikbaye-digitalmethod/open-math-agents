import Mathlib

/-!
# A297553: columns of Kimberling's up-variation array

Source: https://oeis.org/A297553
Credit: @marcusbuffett

A297553 is the rectangular array R read by antidiagonals whose row n lists, in increasing order,
the positive integers whose base-4 digits have up-variation (total ascent) n. Conjecture
(Clark Kimberling, recorded in A297553): each column, after some number of initial terms,
satisfies a homogeneous linear recurrence relation. This file states that conjecture.

The definitions below are those of the merged statement of the companion entry
https://oeis.org/A297552 (down-variation), which treats both directions with a flag `up`;
here `up = true` throughout.

Zero-index the columns. Width 2*floor(n/3)+k+3 includes the first k+1 positive
numbers of row n. Start the unpadded word with 3 and append the pair 0,3
exactly floor(n/3) times. Then append 3−(n mod 3),3. Each full pair contributes
three to the variation and the final pair contributes the required remainder.
Prepending j additional copies of 3, for j=0,…,k, gives k+1 distinct qualifying
numbers fitting this width. At a common width, lexical digit order is numerical
order. Initial zeros are padding, excluded from the variation.
-/

namespace OMA.S_oeis_a297553

abbrev Digit := Fin 4

/-- All fixed-width base-four words, most significant digit first. -/
def words : ℕ → List (List Digit)
  | 0 => [[]]
  | t+1 => (List.finRange 4).flatMap fun d ↦ (words t).map (d :: ·)

/-- The preceding genuine digit is absent while reading initial zero padding. -/
def next (a : Option Digit) (d : Digit) : Option Digit :=
  if a.isNone && d == 0 then none else some d

/-- The positive change in the selected direction. The first genuine digit is free. -/
def jump (up : Bool) (a : Option Digit) (d : Digit) : ℕ :=
  match a with
  | none => 0
  | some e => if up then d.val - e.val else e.val - d.val

/-- The terminal condition rejects the zero integer. -/
def rowWord (up : Bool) (a : Option Digit) (n : ℕ) : List Digit → Bool
  | [] => a.isSome && n == 0
  | d::w => decide (jump up a d ≤ n) && rowWord up (next a d) (n - jump up a d) w

def value : List Digit → ℕ
  | [] => 0
  | d::w => d.val * 4^w.length + value w

def entry (up : Bool) (n k : ℕ) : ℕ :=
  value (((words (2*(n/3)+k+3)).filter (rowWord up none n))[k]?.getD [])

/-- Every column of the up-variation array eventually satisfies a homogeneous linear
recurrence: `R(n+d, k) = Σ_{j<d} c_j R(n+j, k)` for all `n ≥ N`. -/
theorem main :
    ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ c : ℕ → ℤ, ∃ N : ℕ, ∀ n ≥ N,
      (entry true (n+d) k : ℤ) = ∑ j ∈ Finset.range d, c j * entry true (n+j) k := by
  sorry

end OMA.S_oeis_a297553
