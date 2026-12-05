import Mathlib

/-!
For arbitrary planar nodes choose a radius r exceeding the fill distance on the
rectangle. Integrate the normalized tent functions to obtain positive or zero
weights depending only on the nodes and the integration measure. For an L-Lipschitz
integrand g = f P the error is at most L r times the area. Here μ may be any finite
measure, in particular area restricted to the specified rectangle.

Source: https://mathoverflow.net/questions/160837
-/

namespace OMA.S_mo_160837

open MeasureTheory

noncomputable def tent (r : ℝ) (x a : ℝ × ℝ) : ℝ := max 0 (r - dist x a)

noncomputable def shape {n : ℕ} (a : Fin n → ℝ × ℝ) (r : ℝ) (i : Fin n) (x : ℝ × ℝ) : ℝ :=
  tent r x (a i) / ∑ j, tent r x (a j)

noncomputable def weight {n : ℕ} (μ : Measure (ℝ × ℝ)) (a : Fin n → ℝ × ℝ) (r : ℝ) (i : Fin n) : ℝ :=
  ∫ x, shape a r i x ∂μ

theorem main : ∀ (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (n : ℕ) (a : Fin n → ℝ × ℝ)
    (r : ℝ), (∀ᵐ x ∂μ, ∃ i, dist x (a i) < r) →
    (∀ i, 0 ≤ weight μ a r i) ∧ (∑ i, weight μ a r i) = μ.real Set.univ ∧
    ∀ (g : ℝ × ℝ → ℝ) (L : ℝ), 0 ≤ L → Integrable g μ →
      (∀ᵐ x ∂μ, ∀ i, |g x - g (a i)| ≤ L * dist x (a i)) →
      |(∫ x, g x ∂μ) - ∑ i, weight μ a r i * g (a i)| ≤ L * r * μ.real Set.univ := by sorry

end OMA.S_mo_160837
