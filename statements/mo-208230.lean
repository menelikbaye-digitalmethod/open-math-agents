import Mathlib

/-!
For a pattern consisting of two antipodal points, an avoiding open region on
the sphere is disjoint from its antipodal image. The measure-theoretic bound
below shows that such a region has at most half the total area, since the
antipodal map preserves area. A hemisphere attains this bound.

Source: https://mathoverflow.net/questions/208230
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_208230

open MeasureTheory

theorem main : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α)
    (f : α → α) (s : Set α),
    MeasurableSet (f ⁻¹' s) → Disjoint s (f ⁻¹' s) → μ (f ⁻¹' s) = μ s →
    μ s + μ s ≤ μ Set.univ := by sorry

end OMA.S_mo_208230