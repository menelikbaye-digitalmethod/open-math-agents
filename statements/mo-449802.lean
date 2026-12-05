import Mathlib

/-! Source: https://mathoverflow.net/questions/449802 -/

namespace OMA.S_mo_449802

def HasDistinctCommutingConjugates {G : Type} [Group G] (x : G) : Prop :=
  ∃ g : G, g ≠ x⁻¹ * g * x ∧ Commute g (x⁻¹ * g * x)

/-- Central commutators characterize when distinct commuting conjugates exist, and a moved element of an abelian normal subgroup also suffices. -/
theorem main : ∀ (G : Type) [Group G] (x : G),
  ((∀ g : G, x⁻¹ * g * x * g⁻¹ ∈ Subgroup.center G) →
    (HasDistinctCommutingConjugates x ↔ x ∉ Subgroup.center G)) ∧
  (∀ (A : Subgroup G) [A.Normal], (∀ a b : A, Commute (a : G) (b : G)) →
    (∃ a : A, (a : G) ≠ x⁻¹ * (a : G) * x) →
    HasDistinctCommutingConjugates x) := by sorry

end OMA.S_mo_449802
