import Mathlib

namespace OMA.S_mo_335360

/-- Source: https://mathoverflow.net/questions/335360
The H=1 case of the stated divisibility theorem has an exact count for
finite cyclic groups: if n divides the group order, exactly n elements obey
x^n=1. This proves the question's parenthetical Frobenius assertion in this
special case, not the general subgroup-normalizer theorem. -/
theorem main : ∀ (G : Type) [CommGroup G] [Finite G] [IsCyclic G] (n : ℕ),
    n ∣ Nat.card G → Nat.card {g : G // g^n = 1} = n := by
  sorry

end OMA.S_mo_335360