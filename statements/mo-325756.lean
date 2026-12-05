import Mathlib

/-!
The question asks how many algebraic closures a field can have. Up to isomorphism the answer is
one, and this file states that uniqueness: any two algebraic closures L and M of a field K are
isomorphic as K-algebras.

Source: https://mathoverflow.net/questions/325756
-/

namespace OMA.S_mo_325756

/-- Algebraic closures are unique up to K-isomorphism. -/
theorem main : ∀ (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M],
    IsAlgClosure K L → IsAlgClosure K M → Nonempty (L ≃ₐ[K] M) := by
  sorry

end OMA.S_mo_325756
