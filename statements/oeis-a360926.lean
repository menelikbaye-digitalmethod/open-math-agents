import Mathlib

/-!
# A360926: Smallest number of moves needed to win Integer Lunar Lander with a starting position of (n,n).

Source: https://oeis.org/A360926
Credit: @sobrien032

N. J. A. Sloane (Feb 26 2023):
"The conjectured formula for A360923 implies a formula for a(n)."

The Integer Lunar Lander rules are in A360923 (https://oeis.org/A360923/internal).
A state is an integer pair `(i,j)` of velocity and altitude. A move takes it to
`(i+d,j+i+d)` for `d = -1, 0, 1`. Negative altitudes and velocities are legal.
`Reaches k s t` means a path of exactly `k` moves from `s` to `t`, including the
empty path when `k = 0`. `T i j` is the least path length to `(0,0)` from `(i,j)`
for `i,j ≥ 0`, the domain of the A360923 table. These starts can all reach the goal:
brake to velocity zero, then lower altitude one unit at a time with velocities `-1,0`.
Thus the natural infimum in `T` is the minimum of a nonempty set.

Both entries have offset `0,2`: indexing starts at 0 and the second term is the
first to exceed 1 in absolute value. A360923 lists its table by antidiagonals;
A360926 gives the main diagonal, `a(n) = T(n,n)` for all `n ≥ 0`.

The referenced formula is A360923 Conjecture 2. Its two premises are
`T(0,j) = 1 + floor(sqrt(4j-3))` for `j > 0` and
`T(i,j) = T(0,j+t_(i-1)) + i` for `i > 0, j ≥ 0`, where `t_k = k(k+1)/2`.
Conjecture 2 also describes the leading column as a consequence of these premises.
The separate neighbor-difference conjecture (Conjecture 1) and the discussion of
forbidding crashes concern other questions in A360923.

The implied diagonal formula is `a(0) = 0` and
`a(n) = n + 1 + floor(sqrt(2n²+2n-3))` for `n > 0`. The zero case is the empty path.
`Nat.sqrt` is the floor of the square root. Both radicands are nonnegative on the
positive-index ranges where they are used, and the triangular quotient is exact.
-/

namespace OMA.S_oeis_a360926

/-- One move updates the velocity by at most one and adds the new velocity to altitude. -/
def LegalMove (source destination : ℤ × ℤ) : Prop :=
  (destination.1 = source.1 - 1 ∨ destination.1 = source.1 ∨
    destination.1 = source.1 + 1) ∧ destination.2 = source.2 + destination.1

/-- A path with exactly the given number of moves. -/
def Reaches : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → Prop
  | 0, source, destination => source = destination
  | moves + 1, source, destination =>
    ∃ next, LegalMove source next ∧ Reaches moves next destination

/-- The minimum number of moves to win from a table position. -/
noncomputable def T (i j : ℕ) : ℕ :=
  sInf {moves : ℕ | Reaches moves ((i : ℤ), (j : ℤ)) (0, 0)}

/-- The diagonal move count, A360926. -/
noncomputable def a (n : ℕ) : ℕ := T n n

/-- The triangular number with index `k`, starting at `t₀ = 0`. -/
def triangular (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The zeroth-row and row-shift formulas of A360923 Conjecture 2. -/
def tableFormula : Prop :=
  (∀ j : ℕ, 0 < j → T 0 j = 1 + Nat.sqrt (4 * j - 3)) ∧
  (∀ i j : ℕ, 0 < i → T i j = T 0 (j + triangular (i - 1)) + i)

/-- The formula obtained by setting `i = j = n` in the table formulas. -/
def diagonalFormula (n : ℕ) : ℕ :=
  if n = 0 then 0 else n + 1 + Nat.sqrt (2 * n ^ 2 + 2 * n - 3)

theorem main : tableFormula → ∀ n : ℕ, a n = diagonalFormula n := by
  sorry

end OMA.S_oeis_a360926
