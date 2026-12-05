import Mathlib
/-! # Unramified extensions of a given degree
https://mathoverflow.net/questions/199705
-/
namespace OMA.S_mo_199705
open NumberField
/-- Discriminant tower criterion for absence of finite ramification: the relative discriminant has norm one. -/
def UnramifiedFinite (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] : Prop :=
 (discr L).natAbs = (discr K).natAbs ^ Module.finrank K L
theorem main : ∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K → ∀ n : ℕ, 0 < n → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), Module.finrank K L = n ∧ UnramifiedFinite K L := by sorry
end OMA.S_mo_199705
