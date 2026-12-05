import Mathlib

/-!
# Decidability of representing an integer as a sum of three cubes

Source: https://mathoverflow.net/questions/203957

The post asks whether the following problem is algorithmically decidable by Turing
machines: given an integer c, determine whether there are integers x, y, z with
x^3 + y^3 + z^3 = c. The set of such c is computably enumerable, but no decision
procedure is known; the post also asks for conjectures on the decidability of such
small cubic equations.

Translation choice: computability is Mathlib's `ComputablePred` (a partial recursive
decision function, via the `Primcodable` encoding of the integers), following the
convention of the merged statement for MathOverflow question 319036. A merely classical
`Decidable` instance would be vacuous, since `Classical.propDecidable` applies to any
predicate whatsoever, including algorithmically undecidable ones; this statement instead
asks for a genuinely computable decision procedure for the predicate.
-/

namespace OMA.S_mo_203957

theorem main : ComputablePred (fun c : ℤ => ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c) := by
  sorry

end OMA.S_mo_203957
