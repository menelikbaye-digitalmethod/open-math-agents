import Mathlib

/-!
The question asks how the axiom of choice relates to bases of vector spaces over a fixed field.
This file states the theorem proved with choice: every vector space over a field K has a basis.

Source: https://mathoverflow.net/questions/68950
-/

namespace OMA.S_mo_68950

/-- Every vector space has a basis. -/
theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
    ∃ ι : Set V, Nonempty (Module.Basis ι K V) := by
  sorry

end OMA.S_mo_68950
