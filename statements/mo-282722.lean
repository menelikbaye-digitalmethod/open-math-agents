import Mathlib

/-!
The question asks how the Galois group of a polynomial relates to the symmetries of its roots. This
file states the classical fact that makes the Galois group a group of root permutations: for p over
ℚ, the action of Gal(p) on the complex roots of p is faithful, so Gal(p) embeds in the symmetric
group on those roots.

Source: https://mathoverflow.net/questions/282722
-/

namespace OMA.S_mo_282722

/-- The Galois group of a polynomial acts faithfully on its roots. -/
theorem main : ∀ (p : Polynomial ℚ) [Fact ((p.map (algebraMap ℚ ℂ)).Splits)],
    Function.Injective (Polynomial.Gal.galActionHom p ℂ) := by
  sorry

end OMA.S_mo_282722
