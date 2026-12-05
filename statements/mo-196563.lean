import Mathlib

/-!
# Is the absolute Galois group of the rationals Hopfian?

Source: https://mathoverflow.net/questions/196563
Credit: @max-otc

Claim: every continuous surjective group endomorphism of the absolute Galois group of ℚ is injective.
Conventions: the absolute Galois group is the group of ℚ-algebra automorphisms of AlgebraicClosure ℚ,
with its Krull topology. The question is stated in the direction of the title (Hopfian, i.e. yes).
-/

namespace OMA.S_mo_196563

/-- The absolute Galois group of ℚ, realized as the automorphisms of an algebraic closure of ℚ. -/
abbrev G : Type := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

theorem main : ∀ f : G →* G, Continuous f → Function.Surjective f → Function.Injective f := by
  sorry

end OMA.S_mo_196563
