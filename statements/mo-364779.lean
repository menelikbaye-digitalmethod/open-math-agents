import Mathlib

/-! Source: https://mathoverflow.net/questions/364779 -/

namespace OMA.S_mo_364779

/-- Test the proposed continuous paths using all subsets of the target whose
preimages under the proposed paths are open. This gives a necessary and
sufficient condition for realization by a topology. -/
theorem main :
    ∀ (S : Type) (F : Set (ℝ → S)),
      (∃ T : TopologicalSpace S, ∀ f : ℝ → S,
        f ∈ F ↔ @Continuous ℝ S inferInstance T f) ↔
      ∀ f : ℝ → S, (∀ U : Set S, (∀ g ∈ F, IsOpen (g ⁻¹' U)) →
        IsOpen (f ⁻¹' U)) → f ∈ F := by sorry

end OMA.S_mo_364779
