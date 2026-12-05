import Mathlib

namespace OMA.S_mo_358772

open CategoryTheory

def Generated (test : TopCat.{0} → Prop) : ObjectProperty TopCat.{0} := fun X =>
  ∀ A : Set X, IsClosed A ↔
    ∀ K : Set X, test (TopCat.of K) → IsClosed (Subtype.val ⁻¹' A : Set K)

def IsCartesianClosed (C : Type*) [Category C] : Prop :=
  ∃ _ : CartesianMonoidalCategory C, Nonempty (MonoidalClosed C)

/-- The post specifies countable subcovers for arbitrary open covers. -/
theorem main : IsCartesianClosed (Generated (fun X => LindelofSpace X)).FullSubcategory := by
  sorry

end OMA.S_mo_358772
