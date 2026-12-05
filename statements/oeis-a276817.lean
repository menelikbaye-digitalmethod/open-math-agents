import Mathlib

/-!
# OEIS A276817: Irregular triangle read by rows: T(n,m) = coefficients in power/Fourier series
expansion of an arbitrary anharmonic oscillator's exact differential precession.

Source: https://oeis.org/A276817
OEIS: "(see comments)". Here: some larger values.
-/

namespace OMA.S_oeis_a276817

def a (n : ℕ) : ℤ :=
  [-1,2,6,-3,-16,8,-48,4,30,-20,140,10,-140,420,-5,-48,36,-288,-24,384,-1280,12,-192,-96,
   1920,-3840,6,70,-56,504,42,-756,2772,-28,504,252,-5544,12012,14,-252,-252,2772,2772,
   -24024,36036,-7,-96,80,-800,-6].getD n 0

theorem main : a 25 = -3840 ∧ a 37 = 12012 ∧ a 44 = 36036 ∧ a 43 = -24024 := by
  sorry

end OMA.S_oeis_a276817
