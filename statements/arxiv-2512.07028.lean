import Mathlib

/-!
# The remainder of the Hurwitz zeta expansion of the Gurland ratio tends to zero

Source: https://arxiv.org/abs/2512.07028, Section 2, Open problem 1 (Some inequalities for
Gurland's ratio of the gamma functions)
Credit: @marcusbuffett

For `x, y > 0` the modified Gurland ratio is
`G*(x, y) = Γ(1 + x) Γ(1 + y) / Γ(1 + (x + y)/2)^2`. Theorem 1 of the paper gives, for every
integer `m ≥ 2`, the expansion (4)
`ln G*(x, y) = Σ_{k=1}^{m-1} (1/k) ((x - y)/2)^(2k) ζ(2k, 1 + (x + y)/2) + R_m(x, y)`,
where `ζ(s, b) = Σ_{j ≥ 0} 1/(j + b)^s` is the Hurwitz zeta function. Corollary 1 shows
`R_m(x, y) → 0` when `|x - y| < 2(1 + √(xy))`. Open problem 1 asks whether
`R_m(x, y) → 0` as `m → ∞` holds for every `x, y > 0`.

Here `R_m(x, y)` is defined by (4) as the difference of the logarithm and the partial sum, for
every natural `m` (the limit does not depend on the first terms).
-/

namespace OMA.S_arxiv_2512_07028

open Filter Topology

/-- The Hurwitz zeta function `ζ(s, b) = Σ_{j ≥ 0} 1/(j + b)^s`, for `b > 0`. -/
noncomputable def hurwitz (s : ℕ) (b : ℝ) : ℝ :=
  ∑' j : ℕ, 1 / ((j : ℝ) + b) ^ s

/-- The modified Gurland ratio `G*(x, y)`. -/
noncomputable def gammaRatio (x y : ℝ) : ℝ :=
  Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + (x + y) / 2) ^ 2

/-- The partial sum over `k = 1, ..., m - 1` in (4). -/
noncomputable def partialSum (x y : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 m, ((x - y) / 2) ^ (2 * k) * hurwitz (2 * k) (1 + (x + y) / 2) / (k : ℝ)

/-- The remainder `R_m(x, y)` of (4). -/
noncomputable def remainder (x y : ℝ) (m : ℕ) : ℝ :=
  Real.log (gammaRatio x y) - partialSum x y m

/-- Open problem 1: `R_m(x, y) → 0` as `m → ∞` for every `x, y > 0`. -/
theorem main : ∀ x y : ℝ, 0 < x → 0 < y → Tendsto (remainder x y) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2512_07028
