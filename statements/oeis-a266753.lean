import Mathlib

/-!
# A266753: Decimal representation of the n-th iteration of the 'Rule 163' elementary cellular automaton starting with a single ON (black) cell.

Status: open conjecture (Colin Barker, Jan 20 2016 and Apr 20 2019; Yosu Yurramendi, Jan 22 2017 and Jan 24 2017).

Source: https://oeis.org/A266753

Conjectures listed in the entry, stated below as one conjunction:
* Colin Barker, Jan 20 2016 and Apr 20 2019: a(n) = 5*a(n-1)-4*a(n-2) for n>2.
* Colin Barker, Jan 20 2016 and Apr 20 2019: G.f.: (1-x+2*x^2) / ((1-x)*(1-4*x)).
* Yosu Yurramendi, Jan 22 2017: a(n) = 4*a(n-1) + 2, n>1.
* Yosu Yurramendi, Jan 24 2017 (n range corrected by Karl V. Keller, Jr., May 07 2022):
  a(n) = 2*A020988(n) - A020988(n-1) = A020988(n) + 2^(2n-1) for n > 0,
  where A020988(n) = (2/3)*(4^n-1).

Conventions (as in the merged statement of the sibling entry A266752): Wolfram's elementary rule, the new
cell is bit 4l + 2c + r of 163; stage 0 has a single ON cell at 0 on an all-OFF background and every stage
updates all cells of Z. Offset 0: a(n) is the number whose binary digits, from most to least significant,
are the states of the cells -n, ..., n at stage n. In the last clause 2n - 1 is natural-number subtraction,
which is exact for n > 0.
-/

namespace OMA.S_oeis_a266753

open PowerSeries

/-- Wolfram's code: the new cell is bit 4l + 2c + r of the rule number. -/
def eca (rule : ℕ) (l c r : Bool) : Bool := Nat.testBit rule (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Stage t of Rule 163 from a single ON cell at 0. -/
def state : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => eca 163 (state t (i - 1)) (state t i) (state t (i + 1))

/-- A266753(n): the cells -n..n of stage n read as binary digits, leftmost first. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 * n + 1), if state n ((k : ℤ) - (n : ℤ)) then 2 ^ (2 * n - k) else 0

/-- A020988(n) = (2/3)*(4^n-1). -/
def A020988 (n : ℕ) : ℚ := 2 * (4 ^ n - 1) / 3

theorem main :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = 5 * a (n - 1) - 4 * a (n - 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 4 * X) : PowerSeries ℚ) = 1 - X + 2 * X ^ 2) ∧
    (∀ n : ℕ, 1 < n → (a n : ℚ) = 4 * a (n - 1) + 2) ∧
    (∀ n : ℕ, 0 < n → (a n : ℚ) = 2 * A020988 n - A020988 (n - 1)) ∧
    (∀ n : ℕ, 0 < n → (a n : ℚ) = A020988 n + 2 ^ (2 * n - 1)) := by
  sorry

end OMA.S_oeis_a266753
