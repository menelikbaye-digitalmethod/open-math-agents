import Mathlib

/-!
# Finitely generated skew-fields

Source: https://mathoverflow.net/questions/277642

A commutative field that is finitely generated as a ring is finite (Kaplansky). The
question asks whether the same is true for skew-fields (division rings): must a division
ring that is finitely generated as a ring be finite?

A ring is finitely generated as a ring exactly when it is a finitely generated
`ℤ`-algebra, i.e. `Algebra.FiniteType ℤ D`.
-/

namespace OMA.S_mo_277642

theorem main : ∀ (D : Type) [DivisionRing D], Algebra.FiniteType ℤ D → Finite D := by
  sorry

end OMA.S_mo_277642
