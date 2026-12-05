import FormalConjectures.Wikipedia.Mandelbrot

/-!
Credit: @LordMike

MLC for the multibrot set of exponent n: the set is locally connected. Split on n. For the
degenerate exponents n ≤ 1 the set is explicit: for n = 0 the orbit of 0 is eventually the
constant 1 + c, so the set is all of ℂ; for n = 1 the orbit is k * c, which escapes unless
c = 0, so the set is {0}. Both are locally connected. The remaining case n ≥ 2 (n = 2 is MLC
itself) is the open problem. This split only removes degenerate exponents.
-/

namespace OMA.R_Mandelbrot_MLC_general_exponent_R1

open Mandelbrot

/-- The degenerate exponents n ≤ 1. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → LocallyConnectedSpace (multibrotSet n)

/-- The open case n ≥ 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → LocallyConnectedSpace (multibrotSet n)

theorem main : H1 → H2 → type_of% @Mandelbrot.MLC_general_exponent := by
  intro h1 h2 n
  by_cases hn : n ≤ 1
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_Mandelbrot_MLC_general_exponent_R1
