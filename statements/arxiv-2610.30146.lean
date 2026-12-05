import Mathlib

/-!
# Uniqueness and reconstruction of reciprocal constitutive generators from equilibrium response maps

Source: https://arxiv.org/abs/2610.30146v2
Authors: Jonathan Washburn, Megan Simons

Section 7, Open problems (iii): stability of the fixed-ratio reconstruction (7)
under uniform perturbations of the response curve. The two-site response is
specified by its equilibrium equation (5). The generator and the ratio satisfy
the hypotheses of Theorem 2, and the ratio is held fixed in the perturbed sweep.
The interval can be any finite sweep window, including a restriction of a global
sweep. The conclusion gives the error of the truncated reconstruction at any
point reached by the larger-coordinate curve of the perturbed sweep.
-/

open Set
open scoped BigOperators

namespace OMA.S_arxiv_2610_30146

/-- The derivative of an even, twice continuously differentiable potential
with everywhere positive curvature, as in (2). -/
def IsGenerator (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ Function.Odd g ∧ ∀ x, 0 < deriv g x

/-- The stationarity equation (5) and the location range of Theorem 1.
The continuous extension at the left endpoint has value zero. -/
def IsResponse (g V : ℝ → ℝ) (r B : ℝ) : Prop :=
  ∀ u ∈ Icc 0 B, V u ∈ Icc 0 u ∧ r * g (V u) = g (u - V u)

/-- The perturbed version of `T = τ ∘ ℓ⁻¹` in Theorem 2.
At each input, the two coordinates come from the same measured equilibrium. -/
def IsPerturbedStep (V T : ℝ → ℝ) (S B : ℝ) : Prop :=
  (∀ u ∈ Icc 0 B, V u ∈ Icc 0 u) ∧
  ∀ s ∈ Icc 0 S, ∃ u ∈ Icc 0 B,
    s = max (V u) (u - V u) ∧ T s = min (V u) (u - V u)

/-- If the response has uniform error `δ`, the first term bounds propagation
of that error. The second term uses the near-origin linearization tolerance
`η` on `[0,R]`. Compact-window slope bounds provide `m` and `M`. -/
theorem main :
    ∀ (g : ℝ → ℝ), IsGenerator g → ∀ B : ℝ, 0 ≤ B →
    ∃ (M : NNReal) (m : ℝ), 0 < m ∧ LipschitzOnWith M g (Icc 0 B) ∧
      (∀ t ∈ Icc 0 B, m * t ≤ g t) ∧
      ∀ (V perturbed T : ℝ → ℝ) (r S δ : ℝ),
      0 < r → r ≠ 1 → 0 ≤ S → S ≤ B → 0 ≤ δ →
      IsResponse g V r B → IsPerturbedStep perturbed T S B →
      (∀ u ∈ Icc 0 B, |perturbed u - V u| ≤ δ) →
      ∀ (s : ℝ), s ∈ Icc 0 S → ∀ (n : ℕ) (R η : ℝ), 0 ≤ η →
      let ρ := max r r⁻¹
      let a := deriv g 0
      let E := (ρ + 1) * (M : ℝ) * δ * ∑ i ∈ Finset.range n, ρ ^ i
      (∀ t ∈ Icc 0 R, |g t - a * t| ≤ η * t) →
      (g s + E) / (m * ρ ^ n) ≤ R →
      |ρ ^ n * (T^[n]) s - g s / a| ≤ E / a + η * (g s + E) / (a * m) := by
  sorry

end OMA.S_arxiv_2610_30146
