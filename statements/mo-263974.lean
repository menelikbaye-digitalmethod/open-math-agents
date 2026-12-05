import Mathlib

namespace OMA.S_mo_263974

/-- The upper-unipotent matrices u(t)=[[1,t],[0,1]] form an injective
copy of the additive group in SL₂ over any commutative ring. This gives
the unipotent example mentioned in the question, including over ℚₚ; it
does not classify all subgroups or prove a topological statement.

Source: https://mathoverflow.net/questions/263974
Formalization: The multiplication law, determinant, and injectivity. -/
theorem main : ∀ (R : Type) [CommRing R] (x y : R),
    let u : R → Matrix (Fin 2) (Fin 2) R := fun t => !![1,t;0,1]
    u (x+y) = u x * u y ∧ (u x).det = 1 ∧ (u x = u y ↔ x = y) := by
  sorry

end OMA.S_mo_263974