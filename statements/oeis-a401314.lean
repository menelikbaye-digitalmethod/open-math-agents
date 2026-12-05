import Mathlib.Logic.Function.Iterate

/-!
# OEIS A401314: reaching one in a dynamical system on integers and half-integers

Source: https://oeis.org/A401314
Conjecture: Miquel Cerda.

Store a state x as the natural number y = 2x, as in the OEIS program.
An odd y represents half an odd integer and maps to 6y + 4.
A multiple of four represents an even integer and maps to 3y + 2.
The remaining even y represents an odd integer. Since y is 2 modulo 4,
its successor (y - 2) / 4 is exact. Starting at the integer n and visiting
the integer one therefore means iterating from 2n until reaching 2.
-/

namespace OMA.S_oeis_a401314

def step (y : ℕ) : ℕ :=
  if y % 2 = 1 then 6 * y + 4
  else if y % 4 = 0 then 3 * y + 2
  else (y - 2) / 4

theorem main : ∀ n : ℕ, ∃ k : ℕ, step^[k] (2 * n) = 2 := by
  sorry

end OMA.S_oeis_a401314
