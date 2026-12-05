import Mathlib

/-!
# A360923: Table T(i,j), i >= 0, j >= 0, read by antidiagonals giving the smallest number of moves needed to win Integer Lunar Lander, starting from position (i,j).

Source: https://oeis.org/A360923
Credit: @xor2k

N. J. A. Sloane (Feb 25 2023), in the comment section of A360923:
  Conjecture 2: The zeroth row (0,j) is T(0,j) = 1+ floor(sqrt(4j-3)). j>0.
  Let t_k = k(k+1)/2 be a triangular number.
  Then the i-th row, {(i,j), j>=0}, is given by
    T(i,j) = T(0, j+t_{i-1}) + i for i>0.
  In other words, to get the i-th row, shift the zeroth row to the left by i*(i-1)/2 places
  and add i to each term.
  This would imply that the leading column, T(i,0), is equal to i+1+floor(sqrt(2*i^2-2*i-3))
  for i >= 2.

The whole of Conjecture 2 is formalized as one conjunction: (1) the formula for row 0 (j > 0),
(2) the shift formula for row i > 0 (all j >= 0), (3) the implied formula for the leading
column (i >= 2).

Left out: Conjecture 1 of the same entry (Sloane, Feb 25 2023: every T(i,j) differs from its
eight neighbors by at most 3) is a separate sentence. As stated without exception it is false
(T(1,0) = 1 while its neighbor T(2,1) = 5), and the entry itself records this: M. F. Hasler
(Feb 27 2023) notes that it seems to hold for all (i,j) except (1,0) and (2,1). It is not
formalized here.

Conventions:
* The game rules are those of the entry: a position is a pair (i,j) of integers (velocity,
  altitude; negative values allowed, no crash detection); the 3 legal moves from (i,j) go to
  (i+1,j+i+1), (i,j+i) and (i-1,j+i-1). `Move p q` says that q is reached from p in one move,
  `Reach n p q` that q is reached from p in exactly n moves.
* T(i,j) for i, j >= 0 is the least number of moves leading from (i,j) to (0,0), written as
  sInf of the set of such numbers (the set is nonempty, which follows from the theorem).
* t_{i-1} = (i-1)i/2; floor(sqrt(m)) is Nat.sqrt m; the natural subtractions 4j-3 (j >= 1) and
  2i^2-2i-3 (i >= 2) do not truncate.

Numerical check: a Python breadth-first search with these moves gives
0, 2, 1, 3, 3, 4, 4, 4, 5, 7, 4, 5, 6, 7, 9, 5, 5, 6, 8, 10, ... read by antidiagonals
T(0,s), T(1,s-1), ..., T(s,0); compared with DATA: identical for all 78 terms of the entry.
-/

namespace OMA.S_oeis_a360923

/-- One move of Integer Lunar Lander from p = (velocity, altitude) to q. -/
def Move (p q : ℤ × ℤ) : Prop :=
  q = (p.1 + 1, p.2 + (p.1 + 1)) ∨ q = (p.1, p.2 + p.1) ∨ q = (p.1 - 1, p.2 + (p.1 - 1))

/-- q is reached from p in exactly n moves. -/
def Reach : ℕ → ℤ × ℤ → ℤ × ℤ → Prop
  | 0, p, q => p = q
  | n + 1, p, q => ∃ r, Move p r ∧ Reach n r q

/-- A360923: the smallest number of moves from (i,j) to (0,0). -/
noncomputable def T (i j : ℕ) : ℕ := sInf {n : ℕ | Reach n ((i : ℤ), (j : ℤ)) (0, 0)}

/-- Sloane's Conjecture 2. -/
theorem main :
    (∀ j : ℕ, 0 < j → T 0 j = 1 + Nat.sqrt (4 * j - 3)) ∧
    (∀ i j : ℕ, 0 < i → T i j = T 0 (j + (i - 1) * i / 2) + i) ∧
    (∀ i : ℕ, 2 ≤ i → T i 0 = i + 1 + Nat.sqrt (2 * i ^ 2 - 2 * i - 3)) := by
  sorry

end OMA.S_oeis_a360923
