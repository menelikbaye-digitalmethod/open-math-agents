import Mathlib

/-!
# OEIS A284486: earliest table with every value at most twice on any straight line

Source: https://oeis.org/A284486
Credit: Sudharsan Rajendiran

A284486 is the lexicographically earliest table of positive integers `T(n, k)` (`n, k ≥ 1`),
read by antidiagonals, such that any value appears at most twice on any straight line (of any
slope). The entry conjectures: every value appears twice on every line of rational slope that
contains an infinite number of points.

Conventions: cells are pairs `(n, k)` of positive integers (row `n`, column `k`). As in the
entry's example, antidiagonals `n + k = 2, 3, ...` are read upwards, from the cell with largest
`n` to the cell with `n = 1`; cell `(n', k')` precedes `(n, k)` when `n' + k' < n + k`, or
`n' + k' = n + k` and `n' > n`. Lexicographic minimality in this order is the greedy rule:
`T(n, k)` is the least positive integer `v` such that no two distinct preceding cells with
value `v` are collinear with `(n, k)`. This rule determines `T` uniquely (the order is a
well-order), and we state the conjecture for every `T` satisfying it. Collinearity of three
cells is the vanishing of the integer cross product. The lines through at least two cells are
exactly the lines of rational slope through lattice points; we read the entry's lines of
rational slope as all such lines (rows and columns included), given by two distinct cells
`P ≠ Q`. A line contains infinitely many points when infinitely many cells lie on it. Every
value means every value taken by the table, and appears twice means exactly two cells of the
line carry it.
-/

namespace OMA.S_oeis_a284486

/-- A cell of the table: both coordinates at least `1`. -/
def IsCell (P : ℕ × ℕ) : Prop := 1 ≤ P.1 ∧ 1 ≤ P.2

/-- Cell `P'` is filled before cell `P`: antidiagonals in increasing order, each read upwards
(decreasing row index). -/
def Precedes (P' P : ℕ × ℕ) : Prop :=
  P'.1 + P'.2 < P.1 + P.2 ∨ (P'.1 + P'.2 = P.1 + P.2 ∧ P.1 < P'.1)

/-- The points `P, Q, R` are collinear (vanishing integer cross product). -/
def Collinear3 (P Q R : ℕ × ℕ) : Prop :=
  ((Q.1 : ℤ) - P.1) * ((R.2 : ℤ) - P.2) - ((Q.2 : ℤ) - P.2) * ((R.1 : ℤ) - P.1) = 0

/-- `T` satisfies the greedy (lexicographically earliest) rule of A284486 at every cell. -/
def IsTable (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ P : ℕ × ℕ, IsCell P →
    T P.1 P.2 = sInf {v : ℕ | 1 ≤ v ∧ ¬ ∃ Q R : ℕ × ℕ, Q ≠ R ∧ IsCell Q ∧ IsCell R ∧
      Precedes Q P ∧ Precedes R P ∧ T Q.1 Q.2 = v ∧ T R.1 R.2 = v ∧ Collinear3 P Q R}

/-- The cells on the line through the distinct cells `P` and `Q`. -/
def lineCells (P Q : ℕ × ℕ) : Set (ℕ × ℕ) := {R | IsCell R ∧ Collinear3 P Q R}

theorem main :
    ∀ T : ℕ → ℕ → ℕ, IsTable T →
      ∀ P Q : ℕ × ℕ, IsCell P → IsCell Q → P ≠ Q → (lineCells P Q).Infinite →
        ∀ v : ℕ, (∃ C : ℕ × ℕ, IsCell C ∧ T C.1 C.2 = v) →
          {R : ℕ × ℕ | R ∈ lineCells P Q ∧ T R.1 R.2 = v}.ncard = 2 := by
  sorry

end OMA.S_oeis_a284486
