import Mathlib

/-!
# OEIS A179776: The last zero in a central column of binary trees

Source: https://oeis.org/A179776
Row generator: https://oeis.org/A080069/a080069.py.txt (genA122245)

The row generator applies the base-four tree transformation, reflects
the resulting tree, and wraps its word in an opening and closing bit.
Row r has 2r+4 bits. Its first bit to the right of center is bit r+1,
where bit zero is the least significant bit.
-/

namespace OMA.S_oeis_a179776

/-- A binary tree word with the final leaf included, and its bit width. -/
structure Word where
  bits : ℕ
  width : ℕ

def leaf : Word := ⟨0, 1⟩

def fork (left right : Word) : Word :=
  ⟨2 ^ (left.width + right.width) + left.bits * 2 ^ right.width + right.bits,
    1 + left.width + right.width⟩

def baseFourStep (digit : ℕ) (stack : List Word) : List Word :=
  match digit, stack with
  | 0, rest => fork leaf leaf :: rest
  | 1, right :: rest => fork leaf right :: rest
  | 2, left :: rest => fork left leaf :: rest
  | 3, left :: right :: rest => fork left right :: rest
  | _, rest => rest

def baseFourScan (n : ℕ) (stack : List Word) : List Word :=
  if n ≤ 2 then stack else baseFourScan (n / 4) (baseFourStep (n % 4) stack)
termination_by n
decreasing_by omega

def reflectionStep (stack : List Word) (digit : ℕ) : List Word :=
  match digit, stack with
  | 0, rest => leaf :: rest
  | _, left :: right :: rest => fork right left :: rest
  | _, rest => rest

def rowStep (n : ℕ) : ℕ :=
  let remapped := ((baseFourScan (n / 2) [fork leaf leaf]).headD leaf).bits / 2
  let reflected := (((Nat.digits 2 remapped).foldl reflectionStep [leaf]).headD leaf).bits / 2
  2 * (2 ^ (Nat.digits 2 reflected).length + reflected)

def entry (n : ℕ) : Bool :=
  let row := 4 * n - 2
  ((rowStep^[row - 1]) 44).testBit (row + 1)

theorem main :
    entry 163 = false ∧
    ((Finset.range 163).filter fun i => entry (i + 1) = false).card = 108 ∧
    ∀ n : ℕ, 163 < n → entry n = true := by
  sorry

end OMA.S_oeis_a179776

