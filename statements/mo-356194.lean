import Mathlib

/-!
# R-module structures on ℤ

Source: https://mathoverflow.net/questions/356194

The question asks which rings R admit an R-module structure on the additive group ℤ. Formalized: for a ring
R, ℤ admits an R-module structure if and only if there is a ring homomorphism R → ℤ.
-/

namespace OMA.S_mo_356194
theorem main : ∀ (R : Type*) [Ring R], Nonempty (Module R ℤ) ↔ Nonempty (R →+* ℤ) := by
  sorry
end OMA.S_mo_356194
