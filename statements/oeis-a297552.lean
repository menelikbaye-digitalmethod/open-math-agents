import Mathlib

/-!
# Kimberling's down- and up-variation array conjectures

A297552 lists, in increasing order in row n, all positive integers whose base-four
digits have total descent n when read most significant first. A297553 uses total
ascent. Clark Kimberling conjectured for each array that every fixed column eventually
satisfies a homogeneous linear recurrence. A297555 and A297556 describe the
first columns. See https://oeis.org/A297552 and https://oeis.org/A297553.

Zero-index the columns. Width 2*floor(n/3)+k+3 includes the first k+1 positive
numbers of either row n. Start the unpadded word with 3 and append the pair 0,3
exactly floor(n/3) times. Then append 3−(n mod 3),3. Each full pair contributes
three to both variations and the final pair contributes the required remainder.
Prepending j additional copies of 3, for j=0,…,k, gives k+1 distinct qualifying
numbers fitting this width. At a common width, lexical digit order is numerical
order. Initial zeros are padding, excluded from the variation.
-/

namespace OMA.S_oeis_a297552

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

def Statement : Prop :=
  ∀ up : Bool, ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ c : ℕ → ℤ, ∃ N : ℕ, ∀ n ≥ N,
    (entry up (n+d) k : ℤ) = ∑ j ∈ Finset.range d, c j * entry up (n+j) k

theorem main : Statement := by sorry

end OMA.S_oeis_a297552
