import Mathlib

/-!
The question asks about homeomorphisms between compact Hausdorff spaces. This file states the
standard criterion: a continuous bijection from a compact space to a Hausdorff space is a
homeomorphism.

Source: https://mathoverflow.net/questions/173146
-/

namespace OMA.S_mo_173146

/-- A continuous bijection from a compact space to a Hausdorff space is a homeomorphism. -/
theorem main : ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y), Continuous f → Function.Bijective f → IsHomeomorph f := by
  sorry

end OMA.S_mo_173146
