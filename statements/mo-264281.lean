import Mathlib

/-!
# Translates of an algebraic integer that are units

Source: https://mathoverflow.net/questions/264281
Credit: Sudharsan Rajendiran

Let L / K be an extension of number fields and α ∈ 𝓞_L with α ∉ K. The asker
(MathOverflow question 264281) strongly suspects that only finitely many t ∈ 𝓞_K make
α + t a unit of 𝓞_L (noting this is easy when K = ℚ or K is imaginary quadratic). We state
this finiteness claim (the first, basic question of the post).

Formalization: K is a subfield of the number field L (so K is itself a number field, finite
over ℚ). The elements of 𝓞_K are exactly the elements of 𝓞_L lying in K, so the set in
question is {t : 𝓞 L | (t : L) ∈ K ∧ IsUnit (α + t)}.
-/

namespace OMA.S_mo_264281

open NumberField

theorem main :
    ∀ (L : Type) [Field L] [NumberField L] (K : Subfield L) (α : 𝓞 L),
      (α : L) ∉ K →
        Set.Finite {t : 𝓞 L | (t : L) ∈ K ∧ IsUnit (α + t)} := by
  sorry

end OMA.S_mo_264281
