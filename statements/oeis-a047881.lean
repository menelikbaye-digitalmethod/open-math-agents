import Mathlib

/-!
# A047881: a(n) = Sum_{h=0..n, k=0..n} T(h,k), array T counting knights' moves as in A049604.

Source: https://oeis.org/A047881 (OEIS Foundation, CC BY-SA 4.0).
Credit: @marcusbuffett

A049604: T(i,j) is the least number of knight's moves on an unbounded chessboard from the
corner (0,0) to the square (i,j). The board is the quarter plane: its squares are the pairs of
natural numbers, so a knight never leaves the first quadrant (this is why T(1,1) = 4, as in the
data of A049604).

Formula section of A047881: Conjecture: a(n) = a(n-1) + a(n-2) - 2*a(n-5) + a(n-8) + a(n-9) -
a(n-10) for n > 11. - Chai Wah Wu, May 25 2016

Formalization notes:
* `KnightMove p q`: the coordinates of `q - p` are `(±1, ±2)` or `(±2, ±1)`.
* `reach k` is the set of squares a knight starting at `(0,0)` can occupy after exactly `k`
  moves inside the quarter plane; `T i j` is the least such `k` (`sInf`).
* `a n` sums `T h k` over the square `0 ≤ h, k ≤ n`; the offset is 0 and a(0) = 0.
* The recurrence is stated in the integers for n > 11.
-/

namespace OMA.S_oeis_a047881

/-- A knight's move from the square `p` to the square `q`. -/
def KnightMove (p q : ℕ × ℕ) : Prop :=
  (|(q.1 : ℤ) - p.1| = 1 ∧ |(q.2 : ℤ) - p.2| = 2) ∨
    (|(q.1 : ℤ) - p.1| = 2 ∧ |(q.2 : ℤ) - p.2| = 1)

/-- The squares a knight starting at the corner `(0,0)` can reach in exactly `k` moves. -/
def reach : ℕ → Set (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 => {q | ∃ p ∈ reach k, KnightMove p q}

/-- A049604: the least number of knight's moves from `(0,0)` to `(i,j)`. -/
noncomputable def T (i j : ℕ) : ℕ := sInf {k : ℕ | (i, j) ∈ reach k}

/-- A047881: `a(n) = Sum_{h=0..n, k=0..n} T(h,k)`. -/
noncomputable def a (n : ℕ) : ℕ := ∑ h ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), T h k

/-- Wu's conjecture: the recurrence for n > 11. -/
theorem main : ∀ n : ℕ, 11 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 5) + a (n - 8) + a (n - 9) - a (n - 10) := by
  sorry

end OMA.S_oeis_a047881
