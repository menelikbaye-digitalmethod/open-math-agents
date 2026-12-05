import Mathlib

/-!
# A271036: Number of 4 X 4 X 4 triangular 0..n arrays with some element less than a w, nw or ne neighbor exactly once

Source: https://oeis.org/A271036
Credit: @ZachL111

The sequence is due to R. H. Hardin (Mar 29 2016); it is row 4 of A271034.

Conjectures of the entry, quoted verbatim:
* R. H. Hardin: "Empirical: a(n) = (73/1814400)*n^10 + (169/120960)*n^9 + (1277/60480)*n^8 +
  (3667/20160)*n^7 + (84829/86400)*n^6 + (3953/1152)*n^5 + (87629/11340)*n^4 +
  (324707/30240)*n^3 + (104197/12600)*n^2 + (278/105)*n."
* Colin Barker, Jan 30 2019: "G.f.: 2*x*(17 + 38*x + 17*x^2 + x^3) / (1 - x)^11." and
  "a(n) = 11*a(n-1) - 55*a(n-2) + 165*a(n-3) - 330*a(n-4) + 462*a(n-5) - 462*a(n-6) +
  330*a(n-7) - 165*a(n-8) + 55*a(n-9) - 11*a(n-10) + a(n-11) for n>11."

Formalization notes:
* A 4 X 4 X 4 triangular array of 0..n is a map `x : Fin 10 → Fin (n + 1)` on its ten cells,
  numbered row by row as in the picture of `nbrs`. The w neighbor of a cell is the cell to its
  left in the same row, and the nw and ne neighbors are the cells above it to the left and to
  the right (cells on the border have fewer neighbors). This is the reading of the merged
  statement of the same table for 3 X 3 X 3 triangles, A271035.
* "Exactly once" is read over the (element, neighbor) pairs: exactly one pair has the element
  less than the neighbor; as noted for A271035, the reading that counts elements instead does
  not reproduce the data.
* This reading reproduces the data: exhaustive enumeration of all arrays with exactly these
  definitions gives 34 and 450 for n = 1, 2, and a count of the same definition (a dynamic
  program over the cells in reading order) gives all 24 listed terms (n = 1..24).
* Offset 1. The value `a 0` is 0 (a 0..0 array has no pair with the element less than the
  neighbor), the constant term of the g.f.; the g.f. is the ordinary one, Sum_{n>=1} a(n) x^n,
  stated as an identity of formal power series over `ℚ` with the denominator `(1 - x)^11`
  cleared (it has constant coefficient 1, so it is invertible).
* Hardin's formula carries no range in the entry; it is stated in `ℚ` for every n ≥ 1, the
  indices of the sequence. Barker's recurrence is stated in `ℤ` for every n > 11, as in the
  entry.
-/

namespace OMA.S_oeis_a271036

open PowerSeries Finset

/-- The (cell, neighbor) pairs of a 4 X 4 X 4 triangular array whose ten cells are numbered row
by row,
          0
        1   2
      3   4   5
    6   7   8   9
where the neighbor is the w one (the cell to the left in the same row) or the nw or ne one (the
cells above to the left and to the right). -/
def nbrs : List (Fin 10 × Fin 10) :=
  [(1, 0), (2, 1), (2, 0), (3, 1), (4, 3), (4, 1), (4, 2), (5, 4), (5, 2), (6, 3), (7, 6), (7, 3),
    (7, 4), (8, 7), (8, 4), (8, 5), (9, 8), (9, 5)]

/-- Exactly one element is less than one of its w, nw or ne neighbors, counted over the pairs. -/
def good {N : ℕ} (x : Fin 10 → Fin N) : Prop := (nbrs.filter (fun p => x p.1 < x p.2)).length = 1

instance {N : ℕ} : DecidablePred (@good N) := fun x => by unfold good; infer_instance

/-- A271036: the number of 4 X 4 X 4 triangular 0..n arrays with some element less than a w, nw
or ne neighbor exactly once. -/
def a (n : ℕ) : ℕ := ((univ : Finset (Fin 10 → Fin (n + 1))).filter good).card

/-- Hardin's empirical formula (n ≥ 1), Barker's g.f. and Barker's recurrence (n > 11). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (73 / 1814400) * (n : ℚ) ^ 10 + (169 / 120960) * (n : ℚ) ^ 9 +
      (1277 / 60480) * (n : ℚ) ^ 8 + (3667 / 20160) * (n : ℚ) ^ 7 + (84829 / 86400) * (n : ℚ) ^ 6 +
      (3953 / 1152) * (n : ℚ) ^ 5 + (87629 / 11340) * (n : ℚ) ^ 4 + (324707 / 30240) * (n : ℚ) ^ 3 +
      (104197 / 12600) * (n : ℚ) ^ 2 + (278 / 105) * (n : ℚ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 11 =
      2 * X * (17 + 38 * X + 17 * X ^ 2 + X ^ 3) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 11 * a (n - 1) - 55 * a (n - 2) + 165 * a (n - 3) - 330 * a (n - 4) +
        462 * a (n - 5) - 462 * a (n - 6) + 330 * a (n - 7) - 165 * a (n - 8) + 55 * a (n - 9) -
        11 * a (n - 10) + a (n - 11) := by
  sorry

end OMA.S_oeis_a271036
