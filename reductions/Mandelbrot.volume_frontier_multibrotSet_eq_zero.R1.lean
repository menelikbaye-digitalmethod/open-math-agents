import FormalConjectures.Wikipedia.Mandelbrot

/-!
Credit: @LordMike

The boundary of the multibrot set of exponent n has Lebesgue measure zero. Split on n. For the
degenerate exponents n ≤ 1 the set is explicit: for n = 0 the orbit of 0 is eventually the
constant 1 + c, so the set is all of ℂ (empty boundary); for n = 1 the orbit is k * c, which
escapes unless c = 0, so the set is {0}. The remaining case n ≥ 2 (n = 2 is the Mandelbrot set)
is the open problem. This split only removes degenerate exponents.
-/

namespace OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

open MeasureTheory Mandelbrot

/-- The degenerate exponents n ≤ 1. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → volume (frontier (multibrotSet n)) = 0

/-- The open case n ≥ 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → volume (frontier (multibrotSet n)) = 0

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_multibrotSet_eq_zero := by
  intro h1 h2 n
  by_cases hn : n ≤ 1
  · exact h1 n hn
  · exact h2 n (by omega)

end OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1
