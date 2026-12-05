import Mathlib

/-!
The question asks about an Archimedean ordered field in which every function is smooth. The classical
structure theorem for such fields is stated here: every Archimedean ordered field has an
order-preserving ring embedding into ℝ, so it is isomorphic to an ordered subfield of ℝ.

Source: https://mathoverflow.net/questions/463724
-/

namespace OMA.S_mo_463724

/-- Every Archimedean ordered field embeds in ℝ. -/
theorem main : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K],
    Nonempty (K →+*o ℝ) := by
  sorry

end OMA.S_mo_463724
