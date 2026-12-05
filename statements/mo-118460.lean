import Mathlib

/-!
The question asks how the symmetric group fits the philosophy of the field with one element, where
Sₙ plays the role of GLₙ(𝔽₁). This file states the count that philosophy matches against
|GLₙ(𝔽_q)|: the symmetric group on n letters has n! elements.

Source: https://mathoverflow.net/questions/118460
-/

namespace OMA.S_mo_118460

/-- The symmetric group on n letters has n! elements. -/
theorem main : ∀ n : ℕ, Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  sorry

end OMA.S_mo_118460
