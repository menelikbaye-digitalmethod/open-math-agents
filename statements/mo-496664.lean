import Mathlib

/-!
The question asks what (eˣ − 1)ⁿ, the generating function for surjections onto an n element set,
means at n = −1, and how that is tied to the Bernoulli numbers. This file states the classical
identity behind it: (Σ Bₙ xⁿ / n!) · (eˣ − 1) = x as formal power series over ℚ, so x / (eˣ − 1)
is the generating function of the Bernoulli numbers.

Source: https://mathoverflow.net/questions/496664
-/

namespace OMA.S_mo_496664

/-- The Bernoulli generating function: (Σ Bₙ Xⁿ / n!) · (exp X − 1) = X over ℚ. -/
theorem main : bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X := by
  sorry

end OMA.S_mo_496664
