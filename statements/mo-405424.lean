import Mathlib

/-!
# Groups whose automorphism group has order two

Source: https://mathoverflow.net/questions/405424
Credit: @yhay81

The question classifies by hand the finitely generated abelian groups `G` with
`Aut(G) ≃ ℤ/2ℤ`, and the discussion in the comments concerns whether the group
`ℤ × ℤ/2ℤ` belongs to that list. The claim that it does is stated here: the
additive automorphism group of `ℤ × ℤ/2ℤ` has exactly two elements.
-/

namespace OMA.S_mo_405424

theorem main : Nat.card (AddAut (ℤ × ZMod 2)) = 2 := by
  sorry

end OMA.S_mo_405424
