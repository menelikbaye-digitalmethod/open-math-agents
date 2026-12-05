import Mathlib

/-! # Techniques for computing integrals on G/K
https://mathoverflow.net/questions/463503

Connected product family: take G = Circle × H and K = Circle × {1}.
Then G/K = H, with trivial K-action. For a maximal torus A of H we have
T = Circle × A, T' = K, and T/T' embeds as A. In fact compactness and
commutativity of A suffice, so we prove the obstruction without maximality.
-/
namespace OMA.S_mo_463503
open MeasureTheory
theorem main : ∀ (H : Type*) [Group H] [TopologicalSpace H] [T2Space H]
    [IsTopologicalGroup H] [CompactSpace H] [ConnectedSpace H]
    [MeasurableSpace H] [BorelSpace H], (∃ x y : H, x*y ≠ y*x) →
    ∀ (A : Subgroup H) [CompactSpace A] [IsMulCommutative A]
    (μ : Measure H) [μ.IsHaarMeasure] (ν : Measure A),
    ¬ ∃ u : A → ℝ, ∀ f : H → ℝ, Continuous f →
      (∫ x, f x ∂μ) = ∫ t, u t * f t ∂ν := by sorry
end OMA.S_mo_463503
