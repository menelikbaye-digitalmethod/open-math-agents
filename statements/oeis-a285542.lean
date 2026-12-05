import Mathlib

/-!
# A285542: Decimal representation of the diagonal from the corner to the origin of the n-th stage of growth of the two-dimensional cellular automaton defined by 'Rule 35', based on the 5-celled von Neumann neighborhood.

Status: open conjecture (Colin Barker, Apr 21 2017).

Source: https://oeis.org/A285542

Conjectures from Colin Barker, Apr 21 2017, stated below as one conjunction:
* G.f.: (1 + 2*x - 6*x^2) / ((1 - x)*(1 - 2*x)*(1 + 2*x)*(1 - 2*x^2)).
* a(n) = (-1 - (-2)^n + 2^n + 2^(n/2)*(1+(-1)^n)).
* a(n) = a(n-1) + 6*a(n-2) - 6*a(n-3) - 8*a(n-4) + 8*a(n-5) for n>4.

Conventions (as in Wolfram's numbering and the OEIS program, and as in the merged statement of the sibling
entry A285540): a cell's next state is bit c + 2*s of 35, where c is its current state and s is the number of
ON orthogonal neighbours; at stage 0 only the origin of Z^2 is ON and every stage updates all cells of Z^2
(including the background). Offset 0: a(n) is the number whose binary digits, from most to least
significant, are the states after n steps of the diagonal cells (-n, -n), ..., (0, 0) (corner first).
In the closed form, n/2 is natural-number division; for odd n the factor 1 + (-1)^n vanishes, so the
value of 2^(n/2) there is irrelevant.
The definition below reproduces every term listed in the OEIS entry.
-/

namespace OMA.S_oeis_a285542

open PowerSeries

/-- One step of the two-dimensional outer totalistic Rule 35 on the von Neumann neighborhood. -/
def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 35 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))

/-- Stage n of Rule 35 started from a single ON cell at the origin. -/
def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)

/-- A285542(n): the diagonal cells (-n, -n)..(0, 0) of stage n read in base 2. -/
def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat * 2 ^ (n - i)

theorem main :
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2) : PowerSeries ℚ) = 1 + 2 * X - 6 * X ^ 2) ∧
    (∀ n : ℕ, (a n : ℚ) = -1 - (-2) ^ n + 2 ^ n + 2 ^ (n / 2) * (1 + (-1) ^ n)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - 8 * a (n - 4) + 8 * a (n - 5)) := by
  sorry

end OMA.S_oeis_a285542
