import Mathlib

/-!
# A189007: Number of ON cells after n generations of the 2D cellular automaton described in the comments.

Status: open conjecture (Michael De Vlieger, Nov 02 2022).

Source: https://oeis.org/A189007 (and https://oeis.org/A056791 for the exponent).

The conjecture (formula section of the entry, by Michael De Vlieger, Nov 02 2022):
  a(1) = 1; a(n) = 2^A056791(n-1) for n > 1,
where A056791(m) is the weight (number of 1's) of the binary expansion of m plus the length of the
binary expansion of m.

The automaton, as defined in the comments of the entry: the cells are the squares of the standard
infinite square grid. All cells are initially OFF and a single cell is turned ON at generation 1. At
subsequent generations a cell is ON if and only if exactly one East/West neighbor was ON or exactly
one North/South neighbor was ON (or BOTH of those conditions) in the previous generation.

Formalization notes.
* Cells are points of `ℤ × ℤ`. `grid t x y` is the state of the cell `(x, y)` at generation `t + 1`:
  `grid 0` has the single ON cell `(0, 0)`, and the update reads the two East/West neighbours
  `(x ± 1, y)` and the two North/South neighbours `(x, y ± 1)`; "exactly one of two is ON" is `!=`.
  The state of a cell itself does not enter the rule.
* `a n` (offset 1) counts the ON cells of generation `n`, i.e. of `grid (n - 1)`. The count is taken
  over the square `[-(n-1), n-1] × [-(n-1), n-1]`, which holds every ON cell of that generation: each
  update only reads cells at distance one, so after `t` updates every cell with `|x| + |y| > t` is OFF.
* `A056791 m` is written from its definition (%N of A056791) as the number of 1's plus the number of
  digits of `Nat.digits 2 m`; it is only used for `m = n - 1 ≥ 1`, where this is the binary expansion
  without leading zeros (A056791(0) = 1 is not used).
* With these definitions a(1), ..., a(30) agree with the data of the entry (checked numerically).
-/

namespace OMA.S_oeis_a189007

/-- `grid t x y`: the state of the cell `(x, y)` at generation `t + 1`. -/
def grid : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | t + 1, x, y =>
      (grid t (x - 1) y != grid t (x + 1) y) || (grid t x (y - 1) != grid t x (y + 1))

/-- A189007(n), offset 1: the number of ON cells at generation `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc (-((n - 1 : ℕ) : ℤ)) (n - 1 : ℕ) ×ˢ Finset.Icc (-((n - 1 : ℕ) : ℤ)) (n - 1 : ℕ)).filter
    (fun p => grid (n - 1) p.1 p.2 = true)).card

/-- A056791(m) for m ≥ 1: binary weight of m plus binary length of m. -/
def A056791 (m : ℕ) : ℕ := (Nat.digits 2 m).count 1 + (Nat.digits 2 m).length

/-- De Vlieger's conjecture: a(1) = 1 and a(n) = 2^A056791(n-1) for n > 1. -/
theorem main : a 1 = 1 ∧ ∀ n : ℕ, 1 < n → a n = 2 ^ A056791 (n - 1) := by
  sorry

end OMA.S_oeis_a189007
