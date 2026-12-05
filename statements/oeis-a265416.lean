import Mathlib

/-!
# OEIS A265416: steps to reach 1 or enter a cycle in the sqrt(Pi)*x+1 problem

Source: https://oeis.org/A265416
Credit: Sudharsan Rajendiran

The sqrt(Pi)*x+1 problem: start with a positive integer `x`; if `x` is even, divide it by `2`,
otherwise replace it by `floor(sqrt(Pi) * x + 1)`. The entry lists three possible behaviours of a
trajectory started at `n > 0` (reaching `1`, entering another cycle, or diverging) and its author
conjectures that (iii), a divergent trajectory, cannot occur.

Conventions: the map is `T : ℕ → ℕ` with `T x = x / 2` for even `x` and
`T x = ⌊√π * x + 1⌋₊` for odd `x`. A trajectory is divergent when it is unbounded (a bounded
trajectory of a map on `ℕ` takes finitely many values and so is eventually periodic). The
statement says that for every `n ≥ 1` the trajectory `T^[k] n` is bounded.
-/

namespace OMA.S_oeis_a265416

/-- One step of the sqrt(Pi)*x+1 problem. -/
noncomputable def T (x : ℕ) : ℕ :=
  if Even x then x / 2 else ⌊Real.sqrt Real.pi * (x : ℝ) + 1⌋₊

/-- No trajectory of the sqrt(Pi)*x+1 problem started at a positive integer diverges. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B := by
  sorry

end OMA.S_oeis_a265416
