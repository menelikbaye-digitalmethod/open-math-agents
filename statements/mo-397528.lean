import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Set.Card

/-!
# Finitely many numerical semigroups of a given genus

Source: https://mathoverflow.net/questions/397528
Credit: @yhay81

A numerical semigroup of genus `g` is a submonoid `S` of `(ℕ, +)` whose complement in `ℕ`
(the set of gaps) has exactly `g` elements. The question says that it is not hard to show that
there are only finitely many numerical semigroups of a given genus, and asks whether the
analogous finiteness holds for submonoids of positive braids. The finiteness for `ℕ` is stated
here: for every `g`, the set of additive submonoids of `ℕ` whose complement has cardinality
exactly `g` (as an extended natural number, so the complement is finite) is finite.

Not stated here: the generalisation to `ℕ^d` that the question calls easy, and the question
about braid monoids, which is left open there.
-/

namespace OMA.S_mo_397528

theorem main :
    ∀ g : ℕ, {S : AddSubmonoid ℕ | ((S : Set ℕ)ᶜ).encard = g}.Finite := by
  sorry

end OMA.S_mo_397528
