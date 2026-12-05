import Mathlib

/-!
# OEIS A206198: (n+1) X (n+1) 0..3 arrays with every 2 X 3 or 3 X 2 subblock having exactly one clockwise edge increase

Source: https://oeis.org/A206198
Credit: Sudharsan Rajendiran

A206198(n) (offset 1) is the number of `(n+1) × (n+1)` arrays with entries in `0..3` such that every
`2 × 3` or `3 × 2` (contiguous) subblock has exactly one clockwise edge increase. Colin Barker
conjectured (Jan 18 2018) the g.f.
`4x(64 + 265x + 1284x^2 + 1830x^3 + 3234x^4 - 7224x^5 - 5440x^6)/(1 - 100x^3)` and the recurrence
`a(n) = 100 a(n-3)` for `n > 7`. We state both, as a conjunction.

Conventions: an array is `v : Fin (n+1) → Fin (n+1) → Fin 4` (row, column), read through
`g i j` on natural indices. The edges of a subblock are the 6 edges joining consecutive cells along
its boundary cycle, traversed clockwise (top row left to right, right column downwards, bottom row
right to left, left column upwards), and an edge from cell value `x` to the next cell value `y` is an
increase when `x < y`. The g.f. is stated over `ℚ` with the denominator multiplied across; the
coefficient of `x^0` is taken to be `0` (offset 1), and the recurrence is stated in `ℤ`.
-/

namespace OMA.S_oeis_a206198

/-- The number of clockwise increases along a boundary cycle `c 0, c 1, ..., c 5, c 0`. -/
def ups (c : ℕ → ℕ) : ℕ :=
  ((Finset.range 6).filter fun k => c k < c ((k + 1) % 6)).card

/-- The clockwise boundary cycle of the `2 × 3` subblock with top-left corner `(i, j)`. -/
def cyc23 (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => g i j
  | 1 => g i (j + 1)
  | 2 => g i (j + 2)
  | 3 => g (i + 1) (j + 2)
  | 4 => g (i + 1) (j + 1)
  | _ => g (i + 1) j

/-- The clockwise boundary cycle of the `3 × 2` subblock with top-left corner `(i, j)`. -/
def cyc32 (g : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => g i j
  | 1 => g i (j + 1)
  | 2 => g (i + 1) (j + 1)
  | 3 => g (i + 2) (j + 1)
  | 4 => g (i + 2) j
  | _ => g (i + 1) j

/-- The entries of an `(n+1) × (n+1)` array as a function of natural indices (`0` outside). -/
def ent {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) (i j : ℕ) : ℕ :=
  if h : i < n + 1 ∧ j < n + 1 then (v ⟨i, h.1⟩ ⟨j, h.2⟩ : ℕ) else 0

/-- Every `2 × 3` and every `3 × 2` subblock has exactly one clockwise edge increase. -/
abbrev Good {n : ℕ} (v : Fin (n + 1) → Fin (n + 1) → Fin 4) : Prop :=
  ∀ i < n + 1, ∀ j < n + 1,
    (i + 1 ≤ n → j + 2 ≤ n → ups (cyc23 (ent v) i j) = 1) ∧
    (i + 2 ≤ n → j + 1 ≤ n → ups (cyc32 (ent v) i j) = 1)

open Classical in
/-- A206198(n): the number of good `(n+1) × (n+1)` arrays with entries in `0..3`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin (n + 1) → Fin (n + 1) → Fin 4 => Good v).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - 100 * X ^ 3) =
      4 * X * (64 + 265 * X + 1284 * X ^ 2 + 1830 * X ^ 3 + 3234 * X ^ 4 - 7224 * X ^ 5
        - 5440 * X ^ 6) ∧
    ∀ n > 7, (a n : ℤ) = 100 * a (n - 3) := by
  sorry

end OMA.S_oeis_a206198
