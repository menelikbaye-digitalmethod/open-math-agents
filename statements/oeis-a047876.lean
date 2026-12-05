import Mathlib

/-!
# OEIS A047876: Wu's conjectured recurrence and g.f. for the antidiagonal sums of the knight-distance array

Source: https://oeis.org/A047876 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A047876: a(n) = Sum{T(i,n-i): i=0,1,...,n}, array T as in A049604.
(Clark Kimberling; offset 0; data 0, 6, 8, 8, 12, 18, 22, 28, 36, 42, 52, 64, 68, 82, 98, 104, ...)
A049604: Array T read by diagonals: T(i,j) = least number of knight's moves on unbounded
chessboard from corner (0,0) to square (i,j).
The conjecture, as the entry gives it (Chai Wah Wu, Jun 11 2016):
  a(n) = 2*a(n-3) + a(n-4) - a(n-6) - 2*a(n-7) + a(n-10) for n > 14 (conjectured).
  G.f.: 2*x*(x^13 + x^11 - x^9 - 2*x^8 - 4*x^7 - x^6 + x^5 + 2*x^4 - 4*x^2 - 4*x - 3)
        / (x^10 - 2*x^7 - x^6 + x^4 + 2*x^3 - 1) (conjectured).

Formalization notes:
* The board is the unbounded board with a corner: its squares are the pairs (i, j) of natural
  numbers, and the knight starts on the corner square (0, 0) and never leaves the board. (This is
  the board of A049604: its array has T(1,1) = 4 and T(0,1) = 3, which need the corner.)
* `KnightMove p q`: the squares p and q differ by 1 in one coordinate and by 2 in the other.
* `Reachable k p`: the square p can be reached from (0, 0) in exactly k knight's moves, all
  squares on the way being squares of the board.
* `T i j` is the least such k, as the infimum in ℕ of the set of all such k.
* `a n` = Sum_{i=0..n} T(i, n-i), offset 0 as in the entry: a(0) = 0, a(1) = 6, a(2) = 8.
* The recurrence is stated in ℤ for every n > 14, the entry's range.
* The g.f. is stated in ℤ⟦X⟧ with the denominator cleared:
  (Sum_{n >= 0} a(n) X^n) * (X^10 - 2*X^7 - X^6 + X^4 + 2*X^3 - 1)
    = 2*X*(X^13 + X^11 - X^9 - 2*X^8 - 4*X^7 - X^6 + X^5 + 2*X^4 - 4*X^2 - 4*X - 3).
* Both conjectured formulas are stated, as one conjunction.
* Controls for the proof file: the entry's listed terms a(0), ..., a(15) = 0, 6, 8, 8, 12, 18, 22,
  28, 36, 42, 52, 64, 68, 82, 98, 104, and the first rows of A049604.
-/

namespace OMA.S_oeis_a047876

/-- A knight's move between two squares of the board ℕ × ℕ: the squares differ by 1 in one
coordinate and by 2 in the other. -/
def KnightMove (p q : ℕ × ℕ) : Prop :=
  (((p.1 : ℤ) - q.1).natAbs = 1 ∧ ((p.2 : ℤ) - q.2).natAbs = 2) ∨
  (((p.1 : ℤ) - q.1).natAbs = 2 ∧ ((p.2 : ℤ) - q.2).natAbs = 1)

/-- `Reachable k p`: the square `p` is reached from the corner (0, 0) in exactly `k` knight's
moves on the board ℕ × ℕ. -/
def Reachable : ℕ → ℕ × ℕ → Prop
  | 0, p => p = (0, 0)
  | k + 1, p => ∃ q : ℕ × ℕ, Reachable k q ∧ KnightMove q p

/-- A049604: T(i,j) = the least number of knight's moves from the corner (0, 0) to (i, j). -/
noncomputable def T (i j : ℕ) : ℕ := sInf {k : ℕ | Reachable k (i, j)}

/-- A047876: a(n) = Sum_{i=0..n} T(i, n-i). -/
noncomputable def a (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), T i (n - i)

open PowerSeries in
/-- Wu's conjectures: the recurrence a(n) = 2*a(n-3) + a(n-4) - a(n-6) - 2*a(n-7) + a(n-10) for
n > 14, and the g.f. 2*x*(x^13 + x^11 - x^9 - 2*x^8 - 4*x^7 - x^6 + x^5 + 2*x^4 - 4*x^2 - 4*x - 3)
/ (x^10 - 2*x^7 - x^6 + x^4 + 2*x^3 - 1), with the denominator cleared. -/
theorem main :
    (∀ n : ℕ, 14 < n → (a n : ℤ) =
      2 * a (n - 3) + a (n - 4) - a (n - 6) - 2 * a (n - 7) + a (n - 10)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      2 * X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) := by
  sorry

end OMA.S_oeis_a047876
