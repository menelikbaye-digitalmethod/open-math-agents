import Mathlib

/-!
The question asks for a proof of the Gagliardo-Nirenberg interpolation inequality based on
Jensen's inequality. This file states the finite form of Jensen's inequality used there: for a
convex f : ℝ → ℝ and weights wᵢ ≥ 0 with Σ wᵢ = 1, f(Σ wᵢ xᵢ) ≤ Σ wᵢ f(xᵢ).

Source: https://mathoverflow.net/questions/449366
-/

namespace OMA.S_mo_449366

/-- Jensen's inequality for finitely many points and weights. -/
theorem main : ∀ (f : ℝ → ℝ) (n : ℕ) (w x : Fin n → ℝ), ConvexOn ℝ Set.univ f →
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → f (∑ i, w i * x i) ≤ ∑ i, w i * f (x i) := by
  sorry

end OMA.S_mo_449366
