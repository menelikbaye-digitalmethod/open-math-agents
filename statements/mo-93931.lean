import Mathlib

/-!
# Partitions limit shape and LDP
Source: https://mathoverflow.net/questions/93931
For positive epsilon, the displayed exponential asymptotic tends to zero,
not one. We allow an error tending to zero in the rate, so this also applies
to the logarithmic interpretation of the displayed asymptotic.
This does not assert that an LDP gives that asymptotic for arbitrary sets.
-/

namespace OMA.S_mo_93931

open Filter Topology

theorem main : ∀ (ε : ℝ), 0 < ε → ∀ (p r : ℕ → ℝ),
    Tendsto r atTop (𝓝 ε) →
    (∀ᶠ n in atTop, p n = Real.exp (-(Real.sqrt (n : ℝ)) * r n)) →
    Tendsto p atTop (𝓝 0) := by
  sorry

end OMA.S_mo_93931
