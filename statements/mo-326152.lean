import Mathlib

/-!
# Supremum of certain modified zeta functions at 1

Source: https://mathoverflow.net/questions/326152
Credit: @Aryan-Poonacha

Is this sequence bounded above or below? If yes, what is an upper or lower bound?

The coefficients on odd integers are the Jacobi symbols with numerator minus d.
I use their period 4d and the standard L-function of a periodic function.
The result includes the explicit lower bound zero.
There was no accepted answer on 2026-11-29. Lucia's comment of 2019-03-23
identifies arbitrarily large and small values for Dirichlet L-functions.
I claim only the Lean formalization as this submission's own.
-/

namespace OMA.S_mo_326152

def coeff (d n : ℕ) : ℤ :=
  if Odd n then jacobiSym (-(d : ℤ)) n else 0

noncomputable def value (m : ℕ) : ℝ :=
  (ZMod.LFunction (fun a : ZMod (4 * (m + 1)) =>
    (coeff (m + 1) a.val : ℂ)) 1).re

theorem main : ¬ BddAbove (Set.range value) ∧ ∀ m, 0 ≤ value m := by
  sorry

end OMA.S_mo_326152
