import Mathlib

/-!
# OEIS A270668: domino tilings of odd boards with a central free square

Source: https://oeis.org/A270668
Credit: Sudharsan Rajendiran

A270668 is the triangle read by rows, `T(n, m)` for `0 ≤ m ≤ n`, giving the number of domino tilings of
the `(2n+1) X (2m+1)` board with the central square left free (rotations and flips counted as distinct).
R. J. Mathar conjectured (Mar 23 2016) the g.f. for column 3,
`(-1 - 4x + 543x^2 - 6238x^3 + 17032x^4 - 6238x^5 + 543x^6 - 4x^7 - x^8) /
((x - 1)(x^2 - 7x + 1)(x^2 - 23x + 1)(x^4 - 161x^3 + 576x^2 - 161x + 1))`.

Reading of the conjecture (forced by the data): columns are counted from 1, so column 3 is `m = 2`
(boards of width 5), and the g.f. runs over the nonzero entries of that column, namely
`Σ_k T(2k, 2) x^k`, whose coefficients are `1, 196, 31329, 4941729, ...` (the entries
`T(2,2) = 196`, `T(4,2) = 31329`, `T(6,2) = 4941729` of the triangle; the constant term is the count for
the `1 X 5` board, which is `1 = T(2,0)` by symmetry). The odd-indexed entries `T(2k+1, 2)` vanish by a
coloring argument. We state the g.f. as an identity of formal power series over `ℚ` with the
denominator multiplied across.

Conventions: the board is `Fin (2n+1) × Fin (2m+1)` with central cell `(n, m)`. A domino tiling of the
board minus the center is encoded as its partner map: a function `f` on cells with `f` fixing the
center and, for every other cell `c`, `f c` is orthogonally adjacent to `c` and `f (f c) = c`
(this forces `f c` to be a non-central cell different from `c`). Such maps correspond bijectively to
domino tilings.
-/

namespace OMA.S_oeis_a270668

/-- The cells of the `(2n+1) X (2m+1)` board. -/
abbrev Cell (n m : ℕ) := Fin (2 * n + 1) × Fin (2 * m + 1)

/-- The central cell `(n, m)` of the board. -/
def center (n m : ℕ) : Cell n m :=
  (⟨n, by omega⟩, ⟨m, by omega⟩)

/-- Two cells are orthogonally adjacent (share an edge). -/
def Adj {n m : ℕ} (p q : Cell n m) : Prop :=
  (p.1 = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    (p.2 = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

/-- `T n m`: the number of domino tilings of the `(2n+1) X (2m+1)` board with the central square free,
counted via partner maps. -/
noncomputable def T (n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun f : Cell n m → Cell n m =>
    f (center n m) = center n m ∧
      ∀ c, c ≠ center n m → Adj c (f c) ∧ f (f c) = c)).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun k => (T (2 * k) 2 : ℚ)) *
        ((X - 1) * (X ^ 2 - 7 * X + 1) * (X ^ 2 - 23 * X + 1) *
          (X ^ 4 - 161 * X ^ 3 + 576 * X ^ 2 - 161 * X + 1)) =
      -1 - 4 * X + 543 * X ^ 2 - 6238 * X ^ 3 + 17032 * X ^ 4 - 6238 * X ^ 5 + 543 * X ^ 6 -
        4 * X ^ 7 - X ^ 8 := by
  sorry

end OMA.S_oeis_a270668
