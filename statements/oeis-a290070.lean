import Mathlib

/-!
# A290070: Binary representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 641", based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Jul 20 2017).

Source: https://oeis.org/A290070

Conjectures from Colin Barker, Jul 20 2017, stated below as one conjunction:
* G.f.: (1 + 90*x^3 + 100*x^4) / ((1 - x)*(1 + x)*(1 - 10*x)).
* a(n) = 10*a(n-1) + a(n-2) - 10*a(n-3) = A283504(n) for n > 4 (both equalities).

Conventions (Wolfram's numbering, as in the OEIS program and in the merged statement of the sibling entry
A290072): the outer totalistic Rule 641 on the 5-celled von Neumann neighbourhood runs on ℤ², starting from one
ON cell at (0, 0) on an all-OFF background, and is applied to every cell at each step; the new value of a cell is
bit c + 2 s of 641, where c is its old value and s the number of its four neighbours that are ON.
Offset 0: a(n) is the number whose decimal digits (each 0 or 1), from most to least significant, are the states
at stage n of the diagonal cells (n, n), (n - 1, n - 1), ..., (0, 0); so the cell (i, i) gives the digit of 10^i.
A283504(n) is read in the same way from the x-axis cells (-n, 0), (-n + 1, 0), ..., (0, 0) of the same automaton.
These definitions reproduce the data of both entries.
-/

namespace OMA.S_oeis_a290070

open PowerSeries

/-- One step of the outer totalistic Rule 641 on the 5-celled von Neumann neighbourhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 641 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 641 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A290070(n): the diagonal cells (n, n), ..., (0, 0) of stage n as decimal digits, the corner most
significant (the cell (i, i) is the digit of 10^i). -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) (i : ℤ)).toNat * 10 ^ i

/-- A283504(n): the x-axis cells (-n, 0), ..., (0, 0) of stage n as decimal digits, the left edge most
significant. -/
def A283504 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 10 ^ (n - i)

theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      1 + 90 * X ^ 3 + 100 * X ^ 4 ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (∀ n : ℕ, 4 < n → a n = A283504 n) := by
  sorry

end OMA.S_oeis_a290070
