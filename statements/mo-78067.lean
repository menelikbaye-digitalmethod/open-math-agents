import Mathlib

/-!
Source: https://mathoverflow.net/questions/78067

`G(x) = exp(-x^2)`, `φ` is smooth with compact support in `{1/2 < |x| ≤ 2}` and `0 ≤ φ ≤ 1`,
`G_k(x) = φ(2^{-k} x) G(x)`. The question asks whether `‖Ĝ_k‖_{L¹}` decays (tends to `0`) as
`k → ∞`; the L¹ norm is taken as `eLpNorm _ 1`, valued in `[0, ∞]`. Mathlib's Fourier convention
(`e^{-2πixξ}`) is used: any other convention changes `‖Ĝ_k‖_{L¹}` by a fixed positive factor
only, so the answer does not depend on it. The rate of decay is not part of the statement.
-/

open scoped ContDiff FourierTransform
open MeasureTheory Filter Topology

namespace OMA.S_mo_78067

/-- The truncated Gaussian `G_k(x) = φ(2^{-k} x) e^{-x²}`, as a complex-valued function. -/
noncomputable def truncGauss (φ : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  ((φ ((2 : ℝ) ^ (-(k : ℤ)) * x) * Real.exp (-x ^ 2) : ℝ) : ℂ)

theorem main : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2} → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
    Tendsto (fun k : ℕ => eLpNorm (𝓕 (truncGauss φ k)) 1 volume) atTop (𝓝 0) := by sorry

end OMA.S_mo_78067
