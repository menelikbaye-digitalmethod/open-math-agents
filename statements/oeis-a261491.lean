import Mathlib

/-!
# A261491: Minimum cell perimeter of an n-cell polyomino

Source: https://oeis.org/A261491
Credit: @stoyanov-x

The sequence is `ceiling(2 + sqrt(8*n - 4))`.  The source conjectures that this
is the minimum number of boundary cell-edges of an edge-connected polyomino with
`n` cells.
-/

namespace OMA.S_oeis_a261491

abbrev Cell := Int × Int

/-- Cells sharing one complete side. -/
def Adjacent (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 = y.2 + 1 ∨ y.2 = x.2 + 1)) ∨
    (x.2 = y.2 ∧ (x.1 = y.1 + 1 ∨ y.1 = x.1 + 1))

/-- A finite, nonempty, edge-connected set of cells. -/
def IsPolyomino (S : Finset Cell) : Prop :=
  S.Nonempty ∧
    ∀ x ∈ S, ∀ y ∈ S,
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adjacent a b) x y

/-- Boundary cell-edges, equivalently four edges per cell minus both sides of
each shared edge. -/
noncomputable def perimeter (S : Finset Cell) : Nat := by
  classical
  exact 4 * S.card - ((S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)).card

/-- `p` is the minimum perimeter among all `n`-cell polyominoes. -/
def IsMinimumPerimeter (n p : Nat) : Prop :=
  ∃ S : Finset Cell,
    IsPolyomino S ∧ S.card = n ∧ perimeter S = p ∧
      ∀ T : Finset Cell, IsPolyomino T → T.card = n → p ≤ perimeter T

/-- OEIS A261491 conjecture. -/
theorem main :
    ∀ n : Nat, 1 ≤ n →
      IsMinimumPerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : Real) - 4))) := by
  sorry

end OMA.S_oeis_a261491
