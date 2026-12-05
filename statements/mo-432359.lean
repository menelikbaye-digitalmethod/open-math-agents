import Mathlib

/-!
# Optimizing the modulus of a complex-valued function on a curve

Source: https://mathoverflow.net/questions/432359

On the unit circle the modulus of exp z + sin z achieves its minimum
at −1 and its maximum at 1. On a nonempty compact metric domain, a
finite net and a bound on the variation of the objective give certified
enclosures for both global extrema. A derivative bound supplies a
Lipschitz constant on convex sets, and for a parametrized compact curve
one can apply this to the function composed with the parametrization.
The modulus has Lipschitz constant one, so the same certificate applies
to the modulus of a complex-valued Lipschitz function.
-/

namespace OMA.S_mo_432359

open scoped NNReal

noncomputable def objective (z : ℂ) : ℝ := ‖Complex.exp z + Complex.sin z‖

theorem main :
    (objective (-1) = Real.sin 1 - Real.exp (-1) ∧
      objective 1 = Real.exp 1 + Real.sin 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → objective (-1) ≤ objective z ∧ objective z ≤ objective 1) ∧
    (∀ (X : Type) [MetricSpace X] (K : Set X), IsCompact K → K.Nonempty →
      ∀ δ : ℝ, 0 < δ →
      ∃ s : Finset X, s.Nonempty ∧ (↑s : Set X) ⊆ K ∧
        (∀ x ∈ K, ∃ y ∈ s, dist x y < δ) ∧
        ∀ (L : ℝ≥0) (f : X → ℝ), LipschitzOnWith L f K →
        ∃ lo ∈ s, ∃ hi ∈ s, (∀ y ∈ s, f lo ≤ f y ∧ f y ≤ f hi) ∧
          ∀ x ∈ K, f lo - L * δ ≤ f x ∧ f x ≤ f hi + L * δ) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (K : Set E) (f : E → ℂ) (L : ℝ≥0), Convex ℝ K →
      (∀ x ∈ K, DifferentiableAt ℝ f x) →
      (∀ x ∈ K, ‖fderiv ℝ f x‖₊ ≤ L) →
      LipschitzOnWith L (fun x => ‖f x‖) K := by
  sorry

end OMA.S_mo_432359
