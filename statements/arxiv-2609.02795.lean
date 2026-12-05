import Mathlib

/-!
# Local bounds on the viscous-wave energy primitives

Tahir Boudjeriou and Michael Winkler, *Global smooth behavior in Kuznetsov
and Westervelt type viscous wave equations: A unifying approach covering
W¹,ᑫ-small initial data*, equations (4.3) through (4.5) in Lemma 4.1.
https://arxiv.org/abs/2609.02795

Near the origin the positive coefficient h is bounded above and below by
multiples of its value there. The two oriented integral primitives in
(4.1) and (4.2) then obey the stated product and quadratic bounds.
-/

open scoped NNReal

namespace OMA.S_arxiv_2609_02795

noncomputable def H₁ (h : ℝ × ℝ → ℝ) (ξ σ : ℝ) : ℝ :=
  ∫ t in 0..σ, ξ * h (ξ, t)

noncomputable def H₂ (h : ℝ × ℝ → ℝ) (ξ σ : ℝ) : ℝ :=
  ∫ t in 0..σ, t * h (ξ, t)

theorem main : ∀ (h : ℝ × ℝ → ℝ), ContDiff ℝ 1 h →
    (∃ α : ℝ≥0, 0 < α ∧ ∀ K : Set (ℝ × ℝ), IsCompact K →
      ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ h) K) →
    0 < h (0, 0) →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ξ σ : ℝ, |ξ| ≤ δ → |σ| ≤ δ →
      (h (0, 0) / 2 ≤ h (ξ, σ) ∧ h (ξ, σ) ≤ 2 * h (0, 0)) ∧
      H₁ h ξ σ ≤ 2 * h (0, 0) * |ξ| * |σ| ∧
      h (0, 0) / 4 * σ ^ 2 ≤ H₂ h ξ σ ∧ H₂ h ξ σ ≤ h (0, 0) * σ ^ 2 := by
  sorry

end OMA.S_arxiv_2609_02795
