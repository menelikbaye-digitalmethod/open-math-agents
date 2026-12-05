import Mathlib

/-!
# Operations on ideals in a subring of a number field

Source: https://mathoverflow.net/questions/159415

Formalisation notes.
* The question asks whether, for three ideals I, J, K of a subring R of a number
  field L, the equality (I + J) ∩ K = (I ∩ K) + (J ∩ K) holds in general. We state
  this first question as the universal claim: for every number field L (Mathlib's
  `NumberField`: a field of characteristic zero that is finite dimensional over ℚ),
  every subring R of L and all ideals I, J, K of R, the equality holds.
* For ideals, the sum I + J is the supremum `I ⊔ J` and the intersection I ∩ K is
  the infimum `I ⊓ K`.
* The second question (rings that are local and of finite rank over the p-adic
  integers) is left out.
-/

namespace OMA.S_mo_159415

theorem main : ∀ (L : Type) [Field L] [NumberField L] (R : Subring L) (I J K : Ideal R),
    (I ⊔ J) ⊓ K = I ⊓ K ⊔ J ⊓ K := by
  sorry

end OMA.S_mo_159415
