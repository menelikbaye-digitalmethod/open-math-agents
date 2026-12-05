import Mathlib

/-!
# Finiteness of the periodic orbits of the 5x + 1 map

Source: https://oeis.org/A328010
Credit: @rautej1

The OEIS comment refers to Kontorovich and Lagarias,
"Stochastic Models for the 3x+1 and 5x+1 Problems", §1.2 and §11.1(2)
(https://arxiv.org/abs/0910.1944). They conjecture that there are finitely
many distinct periodic orbits on the integers. Each such orbit is finite,
so this is equivalent to finiteness of the set of periodic points.

We use the ordinary map C₅ of equation (1.4), as in the OEIS entry. The
paper's T₅ of equation (1.5) combines an odd step with the following
halving. Inserting that intermediate even value recovers the C₅ cycle.
The entry illustrates the conjecture with the orbit of 17, whose ten
successive values are 17, 86, 43, 216, 108, 54, 27, 136, 68 and 34.
-/

namespace OMA.S_oeis_a328010

/-- The ordinary 5x + 1 map on the integers. -/
def step (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else 5 * z + 1

/-- Only finitely many integers lie on periodic orbits of the 5x + 1 map. -/
theorem main : (Function.periodicPts step).Finite := by
  sorry

end OMA.S_oeis_a328010
