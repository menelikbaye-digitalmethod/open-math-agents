import Mathlib

/-!
# Every fixed column in Kimberling's base-four total-variation array

Clark Kimberling's A297551 lists in row n all positive integers whose base-four
digit word has sum of absolute differences n between successive digits, in increasing
numerical order. The conjecture concerns every column. A297554 concerns only the
first column. See https://oeis.org/A297551 and https://oeis.org/A297554.

Here columns are zero-indexed. Lexicographic order on all base-four words of a
fixed common width is numerical order. The initial zeros are padding and do not
contribute to variation. Width floor(n/3)+k+2 suffices for column k: begin at
digit 3, alternate 3 and 0 for floor(n/3) steps, and, if necessary, take a final
step of size n mod 3 toward the other extreme. Prefix the result with 0 through
k extra copies of its initial digit 3. These k+1 distinct positive integers
have variation n and have at most the prescribed width.
-/

namespace OMA.S_oeis_a297551

abbrev Digit := Fin 4

/-- All fixed-width base-four words, most significant digit first. -/
def words : ℕ → List (List Digit)
  | 0 => [[]]
  | t+1 => (List.finRange 4).flatMap fun d ↦ (words t).map (d :: ·)

/-- The preceding genuine digit is absent while reading initial zero padding. -/
def next (a : Option Digit) (d : Digit) : Option Digit :=
  if a.isNone && d == 0 then none else some d

def jump (a : Option Digit) (d : Digit) : ℕ :=
  match a with
  | none => 0
  | some e => Nat.dist e.val d.val

/-- The terminal condition rejects the zero integer. -/
def rowWord (a : Option Digit) (n : ℕ) : List Digit → Bool
  | [] => a.isSome && n == 0
  | d::w => decide (jump a d ≤ n) && rowWord (next a d) (n - jump a d) w

def value : List Digit → ℕ
  | [] => 0
  | d::w => d.val * 4^w.length + value w

def entry (n k : ℕ) : ℕ :=
  value (((words (n/3+k+2)).filter (rowWord none n))[k]?.getD [])

def Statement : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ c : ℕ → ℤ, ∃ N : ℕ, ∀ n ≥ N,
    (entry (n+d) k : ℤ) = ∑ j ∈ Finset.range d, c j * entry (n+j) k

theorem main : Statement := by sorry

end OMA.S_oeis_a297551
