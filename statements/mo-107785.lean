import Mathlib
/-! # In ZF, when is a disjoint union of metrizable spaces metrizable?
https://mathoverflow.net/questions/107785 -/
namespace OMA.S_mo_107785
universe u v
def Compatible (A : Type*) (t : TopologicalSpace A) := {m : MetricSpace A // m.toUniformSpace.toTopologicalSpace = t}
theorem main : ∀ {ι : Type u} {X : ι → Type v} [t : ∀ i, TopologicalSpace (X i)],
    (∀ i, Nonempty (Compatible (X i) (t i))) →
      (Nonempty (Compatible (Σ i, X i) instTopologicalSpaceSigma) ↔
        Nonempty (∀ i, Compatible (X i) (t i))) := by sorry
end OMA.S_mo_107785
