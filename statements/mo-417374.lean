import Mathlib

/-!
# No solutions to x⁴ + y⁴ = z² in nonzero integers

The question asks for the broader context of a lemma: over a regular local Henselian ring with
quadratically closed residue field, `X⁴ + Y⁴ = Z²` has no pairwise coprime solutions in the maximal
ideal. Formalized here: the classical case over the integers, Fermat's theorem that
`x⁴ + y⁴ = z²` has no solution with `x, y` nonzero.

Source: https://mathoverflow.net/questions/417374
-/

namespace OMA.S_mo_417374

theorem main : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  sorry

end OMA.S_mo_417374
