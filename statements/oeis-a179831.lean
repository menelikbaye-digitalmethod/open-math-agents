import Mathlib

/-!
# OEIS A179831: the last zero in a tree-sequence quadrisection

Source: https://oeis.org/A179831
Definition chain: A179831(n) = A179830(4*n+1), where A179830 is the
first central column of the binary words A179757, flattened in A179763.
The formula and cross-references determine this sequence; the inherited
fourth central column of A122242 phrase in the title is inconsistent
with these formulas.

A179757 iterates the same tree map as A122242, starting from 56 instead
of 42. Row r has 2*r+4 bits. The selected flattened index is r^2+4*r-4;
the preceding rows contain r^2+3*r-4 bits. Thus the selected bit is r+4
(counting from zero at the least significant end), with r=4*n+1.

Row-generator reference: https://oeis.org/A080069/a080069.txt.
The Word and rowStep definitions reuse the encoding formalized for
A179771 by Sudharsan Rajendiran in upstream PR82814.
-/

namespace OMA.S_oeis_a179831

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
  ((rowStep^[4 * n]) 56).testBit (4 * n + 5)

theorem main :
    entry 164 = false ∧
    ((Finset.range 164).filter fun i => entry (i + 1) = false).card = 119 ∧
    ∀ n : ℕ, 164 < n → entry n = true := by
  sorry

end OMA.S_oeis_a179831

