import Mathlib

/-!
# A363381: n-cell patterns that tile an n x n square

Source: https://oeis.org/A363381
Credit: @trnorga

`n` unit cells of an `n x n` square form an `n`-cell pattern (a quasi-polyomino)
when `n - 1` further copies of them, moved by rigid motions of the square,
tile the square again.  Below, a cell is a pair of integer coordinates, a rigid
motion is a symmetry of the square (a swap of the coordinates, an independent
sign change of each, then a translation), and a pattern is a set of `n` cells of
the board.

The entry states two conjectures; M. F. Hasler's comment of Jun 15 2025 notes
that they are equivalent (a composite `n = f1 * f2` always has a second tiling
by `f1 x f2` rectangles, so the second conjecture implies the first):

  Conjecture by Andrew Young: for an `n x n` square, where `n` is an odd prime,
  there is only one `n`-cell pattern.
  Conjecture by Andrew Young and Thomas Young: an odd integer `n >= 3` is prime
  iff there exists only one `n`-cell pattern for an `n x n` square.

The sharper second form is stated below; it is also the entry's formula line
(for `n > 1`, `a(n) = 1` iff `n` is an odd prime).  Counting the patterns of the
first six boards gives `1, 2, 1, 60, 1, 102`, as in the entry.
-/

namespace OMA.S_oeis_a363381

/-- A cell of the integer grid. -/
abbrev Cell : Type := ℤ × ℤ

/-- A rigid motion of the square grid: swap the two coordinates if `swap`,
negate either coordinate if `negx` / `negy`, then translate by a vector. -/
structure Motion where
  swap : Bool
  negx : Bool
  negy : Bool

/-- The image of a cell under the linear part of a rigid motion. -/
def Motion.move (m : Motion) (c : Cell) : Cell :=
  let p : Cell := if m.swap then (c.2, c.1) else (c.1, c.2)
  (if m.negx then -p.1 else p.1, if m.negy then -p.2 else p.2)

/-- The image of a set of cells under a rigid motion followed by a translation
by `v`.  This is one copy of the pattern. -/
def copy (P : Finset Cell) (m : Motion) (v : Cell) : Finset Cell :=
  P.image (fun c => m.move c + v)

/-- Two sets of cells are congruent when one is a rigid image of the other. -/
def Congruent (P Q : Finset Cell) : Prop :=
  ∃ m : Motion, ∃ v : Cell, Q = copy P m v

/-- The `n x n` board: the cells `(x, y)` with `0 <= x < n` and `0 <= y < n`. -/
def board (n : ℕ) : Finset Cell :=
  ((Finset.range n).product (Finset.range n)).image
    (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))

/-- An `n`-cell pattern of the `n x n` board: `n` cells of the board whose `n`
rigid copies tile the board. -/
def IsPattern (n : ℕ) (P : Finset Cell) : Prop :=
  P.card = n ∧ P ⊆ board n ∧
    ∃ (m : Fin n → Motion) (v : Fin n → Cell),
      (∀ j : Fin n, copy P (m j) (v j) ⊆ board n) ∧
      (∀ j j' : Fin n, j ≠ j' →
        copy P (m j) (v j) ∩ copy P (m j') (v j') = ∅) ∧
      (∀ x : Cell, x ∈ board n → ∃ j : Fin n, x ∈ copy P (m j) (v j))

/-- Conjecture (Andrew Young and Thomas Young): an odd integer `n >= 3` is
prime if and only if the `n x n` board has only one `n`-cell pattern, that is,
all its `n`-cell patterns are congruent. -/
theorem main : ∀ n : ℕ, Odd n → 3 ≤ n →
    (Nat.Prime n ↔ ∃ P : Finset Cell,
      IsPattern n P ∧ ∀ Q : Finset Cell, IsPattern n Q → Congruent P Q) := by
  sorry

end OMA.S_oeis_a363381
