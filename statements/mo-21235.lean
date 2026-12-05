import Mathlib

open Bundle Set
open scoped Manifold

namespace OMA.S_mo_21235

/-- The tangent bundle on a `C¹` manifold is a vector bundle. Over a chart
domain the standard bundle chart lands in the product of that domain with
the model vector space, and its fiber component is the derivative of a
coordinate change. -/
theorem main : ∀ (E H M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I 1 M],
    VectorBundle ℝ E (TangentSpace I : M → Type) ∧
      ∀ x : M,
        let e := trivializationAt E (TangentSpace I) x
        e.source = Bundle.TotalSpace.proj ⁻¹' (chartAt H x).source ∧
        e.target = (chartAt H x).source ×ˢ (univ : Set E) ∧
        ∀ z : TangentBundle I M, e z =
          (z.1, fderivWithin ℝ
            ((chartAt H x).extend I ∘ ((chartAt H z.1).extend I).symm)
            (range I) ((chartAt H z.1).extend I z.1) z.2) := by
  sorry

end OMA.S_mo_21235
