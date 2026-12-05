import Mathlib

/-!
# A289405: Binary representation of the diagonal from the origin to the corner of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 566', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Jul 05 2017).

Source: https://oeis.org/A289405

Conjectures from Colin Barker, Jul 05 2017, stated below as one conjunction:
* G.f.: 1 / ((1 - 10*x)*(1 - 10*x^2)).
* a(n) = 10*a(n-1) + 10*a(n-2) - 100*a(n-3) for n>2.

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of the sibling
entry A289404): a cell's next state is bit c + 2*s of 566, where c is its current state and s is the number
of ON orthogonal neighbours; at stage 0 only the origin of Z^2 is ON and every stage updates all cells of
Z^2 (including the background). The rule and the initial state are invariant under the symmetries of the
square. Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are
the states after n steps of the cells (0, 0), (1, 1), ..., (n, n).
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a289405

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 566 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 566 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 566 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A289405(n): the diagonal cells (0, 0), ..., (n, n) of stage n read as decimal digits. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), if state n k k then (10 : ℤ) ^ (n - k) else 0

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - 10 * X) * (1 - 10 * X ^ 2) : PowerSeries ℚ) = 1) ∧
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 10 * a (n - 1) + 10 * a (n - 2) - 100 * a (n - 3)) := by
  sorry

end OMA.S_oeis_a289405
