import Mathlib

/-!
# The mean value of the principal argument of `ζ` on the critical line

Source: https://mathoverflow.net/questions/407685
Credit: @jarrettbranch

The question asks about the distribution of `(1/π) Arg ζ(1/2 + 2πit) ∈ (-1, 1]`, where `Arg` is the
principal value of the argument: *does it have mean value `0`? In other words, is it true that
`lim_{x→∞} (1/x) ∫_0^x (1/π) Arg ζ(1/2 + 2πit) dt = 0`?*

Conventions:
* `ζ` is `riemannZeta` and `Arg` is `Complex.arg` (the principal value in `(-π, π]`, with
  `arg 0 = 0`, which only affects a null set). The integral is the interval integral.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_407685

open Filter Topology

/-- The question of mo-407685, in the affirmative. -/
theorem main : Tendsto (fun x : ℝ => (1 / x) * ∫ t in (0 : ℝ)..x,
    (1 / Real.pi) * Complex.arg (riemannZeta (1 / 2 + 2 * Real.pi * Complex.I * t))) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_407685
