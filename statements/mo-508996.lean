import Mathlib

namespace OMA.S_mo_508996

def Generates {G : Type} [Group G] (t : Fin 3 → G) : Prop :=
  Subgroup.closure (Set.range t) = ⊤

/-- Generating triples in the same three prescribed conjugacy classes are
simultaneously conjugate. -/
def IsRigid {G : Type} [Group G] (t : Fin 3 → G) : Prop :=
  ∀ s : Fin 3 → G, Generates s → (∀ i, IsConj (t i) (s i)) →
    ∃ g : G, ∀ i, s i = g * t i * g⁻¹

/-- MathOverflow 508996, the existence question. Does a nonabelian finite
simple group admit a rigid generating triple of involutions? -/
theorem main :
    ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧
      (∃ x y : G, x * y ≠ y * x) ∧
      ∃ t : Fin 3 → G, (∀ i, orderOf (t i) = 2) ∧ Generates t ∧ IsRigid t := by
  sorry

end OMA.S_mo_508996
