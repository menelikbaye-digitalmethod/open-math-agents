import Mathlib

/-!
# Rings whose only unit is the identity

Source: https://mathoverflow.net/questions/414360
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for a non-commutative left duo ring whose only unit is the identity, and notes
in passing that if the only unit of a ring `R` is the identity, then `R` has characteristic `2` and
the Jacobson radical of `R` is trivial.
Formalized: that side remark, for every nonzero associative unital ring `R` in which every unit
equals `1` (this covers left duo rings; no duo hypothesis is needed): `CharP R 2`, and the
Jacobson radical (`Ideal.jacobson ⊥`, the intersection of the maximal left ideals) is zero.
NOT formalized: the existence question for a non-commutative left duo ring with trivial unit
group, which is the actual question.
-/

namespace OMA.S_mo_414360

theorem main : ∀ (R : Type) [Ring R] [Nontrivial R], (∀ u : Rˣ, u = 1) →
    CharP R 2 ∧ Ideal.jacobson (⊥ : Ideal R) = ⊥ := by
  sorry

end OMA.S_mo_414360
