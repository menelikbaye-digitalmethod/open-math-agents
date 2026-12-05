import Mathlib

/-!
# OEIS A397153: maximum length of a snake polyomino in a 12 X n rectangle

Source: https://oeis.org/A397153
Credit: Sudharsan Rajendiran

A397153(n) (offset 1) is the maximum length (number of cells) of a snake polyomino in a
`12 X n` rectangle. The entry gives the conjectured g.f.
`x(12 + 6x + 8x^2 + 7x^3 + 7x^4 + 7x^5 - 4x^6 + x^7 + 2x^10 - x^11 - x^16 + x^17 - x^18) /
((1 - x)^2 (1 + x)(1 - x + x^2)(1 + x + x^2))`. We state it as an identity of formal power
series over `ℤ` with the denominator multiplied across and the coefficient of `x^0` set to `0`
(the sequence starts at offset 1).

Conventions: cells of the rectangle are `Fin 12 × Fin n`; two cells are adjacent when they
share an edge. A snake polyomino is a sequence of distinct cells `c_1, ..., c_k` in which two
cells are adjacent exactly when they are consecutive (an induced path of the grid; a single
cell is a snake of length 1). `a n` is the largest length of a snake in the rectangle.
-/

namespace OMA.S_oeis_a397153

/-- Two cells of the `12 X n` rectangle share an edge. -/
def Adj {n : ℕ} (p q : Fin 12 × Fin n) : Prop :=
  ((p.1 : ℕ) = q.1 ∧ ((p.2 : ℕ) + 1 = q.2 ∨ (q.2 : ℕ) + 1 = p.2)) ∨
    ((p.2 : ℕ) = q.2 ∧ ((p.1 : ℕ) + 1 = q.1 ∨ (q.1 : ℕ) + 1 = p.1))

/-- `l` is a snake polyomino: distinct cells, adjacent exactly when consecutive. -/
def IsSnake {n : ℕ} (l : List (Fin 12 × Fin n)) : Prop :=
  l.Nodup ∧ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
    (Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i))

/-- A397153(n): the maximum length of a snake polyomino in a `12 X n` rectangle. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ l : List (Fin 12 × Fin n), IsSnake l ∧ l.length = k}

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) * (1 + X + X ^ 2)) =
      X * (12 + 6 * X + 8 * X ^ 2 + 7 * X ^ 3 + 7 * X ^ 4 + 7 * X ^ 5 - 4 * X ^ 6 + X ^ 7 +
        2 * X ^ 10 - X ^ 11 - X ^ 16 + X ^ 17 - X ^ 18) := by
  sorry

end OMA.S_oeis_a397153
