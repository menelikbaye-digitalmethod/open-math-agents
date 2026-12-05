import Mathlib

/-!
# Limits and monotonicity of the correlation of bivariate L_p-norm spherical copulas

Source: https://arxiv.org/abs/2206.10180 (Carole Bernard, Alfred Müller, Marco Oesting,
L_p-norm spherical copulas, Section 3.1, Theorem 8)

> Theorem. If X⁺ = (X₁⁺, X₂⁺) has a positive L_p-norm symmetric copula, then its correlation
> coefficient is given by
> ρ_p = 4 Γ(2/p)² / (Γ(1/p) · Γ(3/p)) − 3
> with lim_{p→1} ρ_p = −1, lim_{p→∞} ρ_p = 0 and p ↦ ρ_p increasing.

What is stated: the second half of the theorem, i.e. the three properties of the closed formula
ρ_p above: ρ_p → −1 as p → 1 (from the right, p > 1), ρ_p → 0 as p → ∞, and p ↦ ρ_p is
strictly increasing on [1, ∞). The first half (that this formula is the correlation coefficient
of the copula) is not stated here; ρ_p is defined directly by the formula.

Conventions: Γ is Mathlib's `Real.Gamma`; p ranges over the reals, the limits are
`Filter.Tendsto` along `𝓝[>] 1` and `Filter.atTop`; increasing is `StrictMonoOn` on
`Set.Ici 1` (the range p ≥ 1 of the paper).
-/

namespace OMA.S_arxiv_2206_10180

open Real Filter Topology

/-- The closed formula `ρ_p = 4 Γ(2/p)² / (Γ(1/p) Γ(3/p)) − 3` of the paper. -/
noncomputable def rho (p : ℝ) : ℝ :=
  4 * Gamma (2 / p) ^ 2 / (Gamma (1 / p) * Gamma (3 / p)) - 3

theorem main : Tendsto rho (𝓝[>] 1) (𝓝 (-1)) ∧ Tendsto rho atTop (𝓝 0) ∧
    StrictMonoOn rho (Set.Ici 1) := by
  sorry

end OMA.S_arxiv_2206_10180
