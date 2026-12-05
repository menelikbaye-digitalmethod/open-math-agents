import Mathlib

/-!
# OEIS A270705: representations n = x^2 pen(x) + pen(y) + pen(z) with generalized pentagonal numbers

Source: https://oeis.org/A270705
Credit: Sudharsan Rajendiran

A270705(n) (offset 0) counts the ways to write `n` as `x^2 pen(x) + pen(y) + pen(z)` with
`pen(x) = x(3x+1)/2` and integers `x, y, z` (the Mathematica program counts pairs `(x, y)` with
`2 pen(y) ≤ n` for which the remainder is a generalized pentagonal number; this reproduces the
data). Zhi-Wei Sun's conjecture in the entry has three parts, all stated here as a conjunction:

(i) every natural number can be written as `a x^2 pen(x) + b pen(y) + c pen(z)` with integers
`x, y, z`, for each `(a, b, c)` among `(j, 1, k)` (`j = 1, 2`; `k = 1, 2, 3, 4`), `(1, 2, 3)`,
`(3, 1, 4)` and `(4, 1, 3)` (the case `(1, 1, 1)` says `a(n) > 0` for all `n`);

(ii) every natural number can be written as `x^2 pen(x) + T(y) + T(z)`, with `T(m) = m(m+1)/2`,
and, for each `(a, b)` among `(1, 2)`, `(1, 4)`, `(2, 2)`, as `a x^2 T(x) + b T(y) + T(z)`, with
integers `x, y, z`;

(iii) every natural number can be written as `x^2 P(x) + pen(y) + pen(z)` with integers `x, y, z`,
for each of the polynomials `P(x)`: `a T(x)` (`a = 1, ..., 5`), `x(5x+3)/2`, `x(3x+1)`,
`x(3x+2)`, `x(7x+1)/2`, `x(4x+1)`, `x(4x+3)`, `x(9x+5)/2`, `x(5x+3)`, `x(11x+9)/2`,
`x(13x+5)/2`, `x(17x+9)/2`, `3x(3x+2)`, `x(11x+2)`.

Conventions: all functions are `ℤ → ℤ`; the divisions by `2` are exact on integers (the
numerators are always even), so integer division `/` gives the intended values.
-/

namespace OMA.S_oeis_a270705

/-- Generalized pentagonal numbers `pen(x) = x(3x+1)/2`. -/
def pen (x : ℤ) : ℤ := x * (3 * x + 1) / 2

/-- Triangular numbers `T(x) = x(x+1)/2`. -/
def tri (x : ℤ) : ℤ := x * (x + 1) / 2

/-- The coefficient triples `(a, b, c)` of part (i). -/
def triples : List (ℤ × ℤ × ℤ) :=
  [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 1, 4),
    (1, 2, 3), (3, 1, 4), (4, 1, 3)]

/-- The coefficient pairs `(a, b)` of the second claim of part (ii). -/
def pairs : List (ℤ × ℤ) := [(1, 2), (1, 4), (2, 2)]

/-- The polynomials `P(x)` of part (iii). -/
def polys : List (ℤ → ℤ) :=
  [fun x => tri x, fun x => 2 * tri x, fun x => 3 * tri x, fun x => 4 * tri x,
    fun x => 5 * tri x, fun x => x * (5 * x + 3) / 2, fun x => x * (3 * x + 1),
    fun x => x * (3 * x + 2), fun x => x * (7 * x + 1) / 2, fun x => x * (4 * x + 1),
    fun x => x * (4 * x + 3), fun x => x * (9 * x + 5) / 2, fun x => x * (5 * x + 3),
    fun x => x * (11 * x + 9) / 2, fun x => x * (13 * x + 5) / 2,
    fun x => x * (17 * x + 9) / 2, fun x => 3 * x * (3 * x + 2), fun x => x * (11 * x + 2)]

theorem main :
    (∀ t ∈ triples, ∀ n : ℕ, ∃ x y z : ℤ,
      (n : ℤ) = t.1 * x ^ 2 * pen x + t.2.1 * pen y + t.2.2 * pen z) ∧
    (∀ n : ℕ, ∃ x y z : ℤ, (n : ℤ) = x ^ 2 * pen x + tri y + tri z) ∧
    (∀ q ∈ pairs, ∀ n : ℕ, ∃ x y z : ℤ, (n : ℤ) = q.1 * x ^ 2 * tri x + q.2 * tri y + tri z) ∧
    (∀ P ∈ polys, ∀ n : ℕ, ∃ x y z : ℤ, (n : ℤ) = x ^ 2 * P x + pen y + pen z) := by
  sorry

end OMA.S_oeis_a270705
