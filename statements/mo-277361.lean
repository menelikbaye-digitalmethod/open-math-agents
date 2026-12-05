import Mathlib

/-!
# Torsion in a quadratic field modulo the rationals

Source: https://mathoverflow.net/questions/277361

Question (MathOverflow 277361). Let `E` be a quadratic number field. Is there a nice description
of the torsion subgroup of `E^× / ℚ^×`? Is it finite? How does it change when varying the
field `E`?

`main` states the answer to the precise part of the question: yes, it is finite. For every
number field `E` of degree `2` over `ℚ`, the torsion subgroup of the quotient of the unit group
`Eˣ` by the image of `ℚˣ` is finite.
-/

namespace OMA.S_mo_277361

/-- The torsion subgroup of `E^× / ℚ^×` is finite for every quadratic number field `E`. -/
theorem main :
    ∀ (E : Type) [Field E] [NumberField E], Module.finrank ℚ E = 2 →
      Finite (CommGroup.torsion (Eˣ ⧸ (Units.map (algebraMap ℚ E).toMonoidHom).range)) := by
  sorry

end OMA.S_mo_277361
