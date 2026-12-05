import Mathlib

namespace OMA.S_mo_197794
/-- Likelihood convexification (https://mathoverflow.net/questions/197794): even smooth positive likelihoods on the positive half-line need not admit a convex objective with the same global minimizers. For every prescribed radius, the convex envelope can moreover have a global minimizer farther than that radius from every true solution. -/
theorem main : ∀ R : ℝ, 0 < R →
    ∃ L : ℝ → ℝ, ContDiff ℝ ⊤ L ∧ (∀ x, 0 < L x) ∧
      let D := Set.Ioi (0 : ℝ)
      let f := fun x => -Real.log (L x)
      (∃ x, IsMinOn f D x ∧ x ∈ D) ∧
      (¬ ∃ g : ℝ → ℝ, ConvexOn ℝ D g ∧
        ∀ x ∈ D, IsMinOn g D x ↔ IsMinOn f D x) ∧
      (∃ g : ℝ → ℝ, ConvexOn ℝ D g ∧ (∀ x ∈ D, g x ≤ f x) ∧
        (∀ h : ℝ → ℝ, ConvexOn ℝ D h → (∀ x ∈ D, h x ≤ f x) →
          ∀ x ∈ D, h x ≤ g x) ∧
        ∃ x ∈ D, IsMinOn g D x ∧ ∀ y ∈ D, IsMinOn f D y → R < |x - y|) := by
  sorry
end OMA.S_mo_197794
