import Mathlib

/-!
# OEIS A273335: Number of active (ON, black) cells at stage 2^n-1 of the 2D cellular automaton defined by Rule 657

Source: https://oeis.org/A273335
Formalization: @VestigeClub

Entry A273335 (offset 0): Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional
cellular automaton defined by Rule 657, based on the 5-celled von Neumann neighborhood.
Initialized with a single black (ON) cell at stage zero.

Conjectures in the entry (all stated below as one conjunction):
* Conjecture: Rule 665 also generates this sequence. (Lars Blomberg, Jul 18 2016)
* Seems to differ from A271061 only at n=1. (R. J. Mathar, Mar 27 2025)
* Conjectures from Colin Barker, May 20 2016:
  - a(n) = 2^(n+2)*(2^n - 1) for n>1.
  - a(n) = 6*a(n-1) - 8*a(n-2) for n>3.
  - G.f.: (1 - 2*x + 32*x^2 - 32*x^3) / ((1 - 2*x)*(1 - 4*x)).

Formalization notes:
* Rule numbering: Wolfram's outer totalistic code on the 5-celled von Neumann neighborhood. The
  next state of a cell at `(i, j)` is bit `c + 2 * s` of `code`, where `c` is its current state
  (`0` or `1`) and `s` is the number of ON cells among its four orthogonal neighbors `(i +- 1, j)`
  and `(i, j +- 1)`.
* Initial condition and evolution: at stage `0`, only `(0, 0)` is ON and every other cell of `ℤ²`
  is OFF. At each stage the rule is applied synchronously to every cell of `ℤ²` (including the
  background).
* Counting convention (offset 0): `onCount code t` counts ON cells in the square `[-t, t]²` after
  `t` steps; `aOf code n = onCount code (2 ^ n - 1)` is the count at stage `2^n - 1`, and
  `a n = aOf 657 n`.
* A271061 is defined as the number of active (ON, black) cells at stage `2^n - 1` of the 2D
  cellular automaton defined by Rule 261 on the 5-celled von Neumann neighborhood (offset 0),
  i.e., `aOf 261 n`.
* The closed form and recurrence are stated in `ℤ` so subtraction is exact. The generating
  function is stated in the formal power series ring `ℚ⟦X⟧`, where the denominator has constant
  term `1` and is therefore a unit.
-/

namespace OMA.S_oeis_a273335

open PowerSeries

/-- `cell code t i j` is the state of cell `(i, j)` after `t` steps of the 2D outer totalistic
cellular automaton with Wolfram code `code` on the 5-celled von Neumann neighborhood, starting
from a single ON cell at `(0, 0)` on an all-OFF background. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

/-- The number of ON cells in the square `[-t, t] × [-t, t]` after `t` steps. -/
def onCount (code t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1),
    if cell code t ((i : ℤ) - t) ((j : ℤ) - t) then 1 else 0

/-- The number of ON cells at stage `2^n - 1` for the automaton with Wolfram code `code`. -/
def aOf (code n : ℕ) : ℕ :=
  onCount code (2 ^ n - 1)

/-- A273335(n): the number of ON cells at stage `2^n - 1` for Rule 657. -/
def a (n : ℕ) : ℕ :=
  aOf 657 n

/-- The ordinary generating function `∑_{n ≥ 0} a(n) X^n`. -/
noncomputable def A : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (a n : ℚ)

theorem main :
    (∀ n : ℕ, aOf 665 n = a n) ∧
    (∀ n : ℕ, a n ≠ aOf 261 n ↔ n = 1) ∧
    (∀ n : ℕ, 1 < n → (a n : ℤ) = 2 ^ (n + 2) * (2 ^ n - 1)) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 8 * (a (n - 2) : ℤ)) ∧
    A = (1 - 2 * X + 32 * X ^ 2 - 32 * X ^ 3) * ((1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  sorry

end OMA.S_oeis_a273335
