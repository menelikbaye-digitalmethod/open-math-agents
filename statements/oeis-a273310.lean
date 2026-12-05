import Mathlib

/-!
# OEIS A273310: Number of active (ON, black) cells at stage 2^n-1 of the 2D cellular automaton defined by Rule 641

Source: https://oeis.org/A273310
Formalization: @VestigeClub

Entry A273310 (offset 0): Number of active (ON, black) cells at stage 2^n-1 of the two-dimensional
cellular automaton defined by Rule 641, based on the 5-celled von Neumann neighborhood.
Initialized with a single black (ON) cell at stage zero.

Conjectures in the entry (all stated below as one conjunction):
* Conjecture: Rules 649, 897 and 905 also generate this sequence. (Lars Blomberg, Jul 17 2016)
* Seems to differ from A271092 only at n=1. (R. J. Mathar, Mar 27 2025)
* Conjecture: a(n) = 4*4^n - 4*2^n - 8, n>1. (Lars Blomberg, Jul 17 2016)
* Conjectures from Colin Barker, Jul 17 2016:
  - a(n) = 7*a(n-1) - 14*a(n-2) + 8*a(n-3) for n>4.
  - G.f.: (1 - 3*x + 26*x^2 - 16*x^3 - 32*x^4) / ((1 - x)*(1 - 2*x)*(1 - 4*x)).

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
  `a n = aOf 641 n`.
* A271092 is defined as the number of active (ON, black) cells at stage `2^n - 1` of the 2D
  cellular automaton defined by Rule 275 on the 5-celled von Neumann neighborhood (offset 0),
  i.e., `aOf 275 n`.
* The closed form and recurrence are stated in `ℤ` so subtraction is exact. The generating
  function is stated in the formal power series ring `ℚ⟦X⟧`, where the denominator has constant
  term `1` and is therefore a unit.
-/

namespace OMA.S_oeis_a273310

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

/-- A273310(n): the number of ON cells at stage `2^n - 1` for Rule 641. -/
def a (n : ℕ) : ℕ :=
  aOf 641 n

/-- The ordinary generating function `∑_{n ≥ 0} a(n) X^n`. -/
noncomputable def A : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (a n : ℚ)

theorem main :
    (∀ n : ℕ, aOf 649 n = a n) ∧
    (∀ n : ℕ, aOf 897 n = a n) ∧
    (∀ n : ℕ, aOf 905 n = a n) ∧
    (∀ n : ℕ, a n ≠ aOf 275 n ↔ n = 1) ∧
    (∀ n : ℕ, 1 < n → (a n : ℤ) = 4 * 4 ^ n - 4 * 2 ^ n - 8) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) + 8 * (a (n - 3) : ℤ)) ∧
    A = (1 - 3 * X + 26 * X ^ 2 - 16 * X ^ 3 - 32 * X ^ 4) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X))⁻¹ := by
  sorry

end OMA.S_oeis_a273310
