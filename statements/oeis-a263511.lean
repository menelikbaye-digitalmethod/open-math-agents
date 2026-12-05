import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Data.Nat.Sqrt

/-!
# Distinct eigenvalues of odd-sided triangular grid graphs and Rule 155

Source: Michael Terhoeven's conjecture of July 12, 2025 in OEIS A263511,
https://oeis.org/A263511. Robert Price contributed the cellular automaton sequence.
-/

namespace OMA.S_oeis_a263511

/-- The triangular grid with `s` edges on each outer side has rows of lengths
1 through `s + 1`. Vertex indices run from left to right in consecutive rows. -/
def vertexCount (s : ℕ) : ℕ := (s + 1) * (s + 2) / 2

/-- The row containing index `a`, obtained by inverting the triangular numbers. -/
def row (a : ℕ) : ℕ := (Nat.sqrt (8 * a + 1) - 1) / 2

/-- Position within a row, starting from zero. The corresponding lattice
coordinates are `(col a, row a - col a)`. -/
def col (a : ℕ) : ℕ := a - row a * (row a + 1) / 2

/-- Two vertices are horizontal neighbors or lie in consecutive rows and
share one of the two sloping lattice lines. -/
def adjacent (a b : ℕ) : Bool :=
  let r := row a
  let s := row b
  let i := col a
  let j := col b
  ((r == s) && ((i + 1 == j) || (j + 1 == i))) ||
    ((r + 1 == s) && ((i == j) || (i + 1 == j))) ||
    ((s + 1 == r) && ((i == j) || (j + 1 == i)))

/-- Rational adjacency matrix of the triangular grid with side length `s`. -/
def adj (s : ℕ) : Matrix (Fin (vertexCount s)) (Fin (vertexCount s)) ℚ :=
  fun a b => if adjacent a.val b.val then 1 else 0

/-- The degree of the minimal polynomial counts the distinct eigenvalues:
this symmetric rational matrix diagonalizes over the reals, and scalar
extension from the rationals to the reals preserves its minimal polynomial. -/
noncomputable def spectralCount (s : ℕ) : ℕ := (minpoly ℚ (adj s)).natDegree

/-- Wolfram rule 155, whose outputs on neighborhoods 111 through 000 are
1, 0, 0, 1, 1, 0, 1, 1. -/
def rule155 (left center right : Bool) : Bool :=
  if left then center == right else !center || right

/-- States on the infinite integer line, initially having only its origin on. -/
def cell : ℕ → ℤ → Bool
  | 0, x => x == 0
  | t + 1, x => rule155 (cell t (x - 1)) (cell t x) (cell t (x + 1))

/-- The number of on cells in the light cone through time `n`. Row `t`
includes both endpoints of the integer interval from `-t` to `t`. -/
def onCount (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (n + 1),
    ((Finset.range (2 * t + 1)).filter fun (j : ℕ) => cell t ((j : ℤ) - (t : ℤ))).card

/-- Terhoeven's conjecture, beginning with the side-three graph at `n = 2`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → spectralCount (2 * n - 1) = onCount n := by
  sorry

end OMA.S_oeis_a263511
