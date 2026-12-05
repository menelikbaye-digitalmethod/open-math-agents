import Mathlib

/-!
# Division rings with finitely generated group of units

Source: https://mathoverflow.net/questions/373158
Credit: @yhay81

The question asks for a classification of division rings whose group of units is finitely
generated, and whether there is any non-trivial example.

A comment on the question settles the commutative case: a field whose multiplicative group is
finitely generated is finite. That claim is stated here: if `K` is a field and the unit group
`Kˣ` is finitely generated as a group, then `K` is finite.

Not stated here: the non-commutative case. The comment cites a published result for division
rings that are finite-dimensional over their centre, and says the general case seems to be
conjectural.
-/

namespace OMA.S_mo_373158

/-- A field whose group of units is finitely generated is finite. -/
theorem main : ∀ (K : Type) [Field K], Group.FG Kˣ → Finite K := by
  sorry

end OMA.S_mo_373158
