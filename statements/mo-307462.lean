import Mathlib

/-!
# Endomorphism monoids do not determine Set-valued functors

Source: https://mathoverflow.net/questions/307462
Credit: @marcusbuffett
-/

namespace OMA.S_mo_307462

open CategoryTheory CategoryTheory.Limits

/-- Even preservation of all small limits and colimits does not suffice. -/
theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (F G : C ⥤ Type),
      HasLimits C ∧ HasColimits C ∧
      PreservesLimits F ∧ PreservesColimits F ∧
      PreservesLimits G ∧ PreservesColimits G ∧
      Nonempty (End F ≃* End G) ∧ IsEmpty (F ≅ G) := by
  sorry

end OMA.S_mo_307462
