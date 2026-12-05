import Mathlib

/-!
# Interpretation of Kazhdan T property cohomologically

Source: https://mathoverflow.net/questions/466818
Credit: @yhay81

The question asks how property (T) relates to the vanishing of `H^1(G, triv)`. A comment on it
says: the `(2,3,7)` triangle group is probably the easiest example of a group with
`H^1(G, triv) = 0` but without property (T). Another comment notes that for a discrete group
`H^1(G, triv) = 0` just means `Hom(G, ℝ) = 0` (with real coefficients) or `Hom(G, ℂ) = 0`.

Stated here: the `H^1` half of that comment. The `(2,3,7)` triangle group
`⟨a, b | a^2, b^3, (ab)^7⟩` is perfect: every homomorphism from it to a commutative group is
trivial. In particular `Hom(G, ℝ) = 0` and `Hom(G, ℂ) = 0` (take `A = Multiplicative ℝ` or
`Multiplicative ℂ`), so `H^1(G, triv) = 0` for these coefficients.

Not stated here: that the triangle group does not have property (T), and the question's
discussion of tangent spaces of representation varieties.
-/

namespace OMA.S_mo_466818

/-- The relations `a^2`, `b^3`, `(ab)^7` on the generators `a = of 0`, `b = of 1`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ 7}

/-- The `(2,3,7)` triangle group `⟨a, b | a^2, b^3, (ab)^7⟩`. -/
abbrev Triangle237 : Type := PresentedGroup rels

/-- Every homomorphism from the `(2,3,7)` triangle group to a commutative group is trivial. -/
theorem main : ∀ (A : Type) [CommGroup A] (f : Triangle237 →* A), f = 1 := by
  sorry

end OMA.S_mo_466818
