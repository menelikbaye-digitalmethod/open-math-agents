import Mathlib

/-!
# Ostrowski's theorem for the rationals

The question asks for a generalization of Ostrowski's theorem. Formalized here: the theorem itself: every
nontrivial absolute value on `ℚ` is equivalent to the usual absolute value or to a `p`-adic one, for
exactly one prime `p`.

Source: https://mathoverflow.net/questions/343853
-/

namespace OMA.S_mo_343853

theorem main : ∀ f : AbsoluteValue ℚ ℝ, f.IsNontrivial →
    f ≈ Rat.AbsoluteValue.real ∨ ∃! p, ∃ (_ : Fact p.Prime), f ≈ Rat.AbsoluteValue.padic p := by
  sorry

end OMA.S_mo_343853
