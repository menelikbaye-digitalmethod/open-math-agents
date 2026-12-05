import Mathlib

/-!
# A uniform bound for Beta(k/2, (d-k)/2) below its mean

Source: https://mathoverflow.net/questions/123074
Credit: Sudharsan Rajendiran

MathOverflow 123074 asks for the best possible upper bound on `P{X < k/d}` where `X` has the Beta
distribution with shape parameters `k/2` and `(d-k)/2`, for integers `0 < k < d` (geometrically,
the proportion of the sphere in `ℝ^d` within a given distance of a `k`-dimensional subspace). The
asker reports numerical evidence that the extremal case is `k = 1` and that for `k = 1` the value
tends to `Φ(1) - Φ(-1)` as `d → ∞` (`Φ` the standard normal cdf), i.e. that the best possible bound
is `Φ(1) - Φ(-1) ≈ 0.6827`. We state this conjectured answer: the bound holds for all `0 < k < d`,
and it is approached along `k = 1`.

Conventions: the Beta cdf is written explicitly as a ratio of integrals,
`P{X < x} = (∫₀ˣ t^(a-1) (1-t)^(b-1) dt) / (∫₀¹ t^(a-1) (1-t)^(b-1) dt)` with real powers, and
`Φ(1) - Φ(-1) = ∫₋₁¹ exp(-t²/2) / √(2π) dt`.
-/

namespace OMA.S_mo_123074

open MeasureTheory Filter Topology

/-- The unnormalised Beta density `t^(a-1) (1-t)^(b-1)`. -/
noncomputable def betaDens (a b t : ℝ) : ℝ :=
  t ^ (a - 1) * (1 - t) ^ (b - 1)

/-- The cdf at `x ∈ [0,1]` of the Beta distribution with shape parameters `a, b > 0`. -/
noncomputable def betaCdf (a b x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, betaDens a b t) / (∫ t in (0 : ℝ)..1, betaDens a b t)

/-- `P{X < k/d}` for `X ~ Beta(k/2, (d-k)/2)`. -/
noncomputable def prob (k d : ℕ) : ℝ :=
  betaCdf ((k : ℝ) / 2) (((d : ℝ) - k) / 2) ((k : ℝ) / d)

/-- `Φ(1) - Φ(-1)`, the standard normal mass of `[-1, 1]`. -/
noncomputable def normalMass : ℝ :=
  ∫ t in (-1 : ℝ)..1, Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)

theorem main :
    (∀ k d : ℕ, 0 < k → k < d → prob k d ≤ normalMass) ∧
      Tendsto (fun d : ℕ => prob 1 d) atTop (𝓝 normalMass) := by
  sorry

end OMA.S_mo_123074
