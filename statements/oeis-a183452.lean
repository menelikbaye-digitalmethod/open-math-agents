import Mathlib

/-!
# OEIS A183452: n X 5 binary arrays with every 1 having exactly three king-move neighbors equal to 1

Source: https://oeis.org/A183452
Credit: Sudharsan Rajendiran

A183452(n), for `n ≥ 1`, is the number of `n X 5` binary arrays with every 1 having exactly three
king-move neighbors equal to 1. R. H. Hardin (Jan 2011) conjectured the g.f. `-x N(x)/D(x)` with the
explicit polynomials below. We state it as an identity of formal power series over `ℚ` with the
denominator multiplied across; the constant term is set to `0` (offset 1, matching the factor `x`).

Conventions: an array is `A : Fin n → Fin 5 → Bool`; the king-move neighbors of `(i, j)` are the
cells `(i', j') ≠ (i, j)` with `|i - i'| ≤ 1` and `|j - j'| ≤ 1`.
-/

namespace OMA.S_oeis_a183452

/-- The number of king-move neighbors of `(i, j)` holding a 1 in `A`. -/
def nbrs {n : ℕ} (A : Fin n → Fin 5 → Bool) (i : Fin n) (j : Fin 5) : ℕ :=
  (Finset.univ.filter (fun q : Fin n × Fin 5 => q ≠ (i, j) ∧ Nat.dist q.1 i ≤ 1 ∧
    Nat.dist q.2 j ≤ 1 ∧ A q.1 q.2 = true)).card

/-- A183452(n): the number of `n X 5` binary arrays in which every 1 has exactly three king-move
neighbors equal to 1. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n → Fin 5 → Bool =>
    ∀ i j, A i j = true → nbrs A i j = 3)).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (-1 + X + X ^ 2 + 60 * X ^ 3 - 52 * X ^ 4 - 58 * X ^ 5 - 1393 * X ^ 6 + 980 * X ^ 7 + 1261 * X ^ 8 + 15867 * X ^ 9 - 7896 * X ^ 10 - 12862 * X ^ 11 - 94858 * X ^ 12 + 24304 * X ^ 13 + 65529 * X ^ 14 + 311194 * X ^ 15 - 20075 * X ^ 16 - 184239 * X ^ 17 - 567185 * X ^ 18 - 37876 * X ^ 19 + 275562 * X ^ 20 + 537480 * X ^ 21 + 73800 * X ^ 22 - 168944 * X ^ 23 - 174456 * X ^ 24 - 8096 * X ^ 25 - 8768 * X ^ 26 - 1952 * X ^ 27 + 1664 * X ^ 28 + 384 * X ^ 29 + 384 * X ^ 30) =
      -X * (1 + 5 * X + 6 * X ^ 2 - 57 * X ^ 3 - 283 * X ^ 4 - 345 * X ^ 5 + 1200 * X ^ 6 + 5942 * X ^ 7 + 7234 * X ^ 8 - 11532 * X ^ 9 - 57080 * X ^ 10 - 67623 * X ^ 11 + 52803 * X ^ 12 + 259034 * X ^ 13 + 285093 * X ^ 14 - 132231 * X ^ 15 - 612804 * X ^ 16 - 600857 * X ^ 17 + 181998 * X ^ 18 + 753306 * X ^ 19 + 607360 * X ^ 20 - 99176 * X ^ 21 - 344072 * X ^ 22 - 182104 * X ^ 23 - 16800 * X ^ 24 - 10592 * X ^ 25 - 288 * X ^ 26 + 2048 * X ^ 27 + 768 * X ^ 28 + 384 * X ^ 29) := by
  sorry

end OMA.S_oeis_a183452
