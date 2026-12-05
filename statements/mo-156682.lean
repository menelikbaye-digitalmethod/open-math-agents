import Mathlib

/-!
# Fusion pattern in a cyclic subgroup of order 8

Source: https://mathoverflow.net/questions/156682
Credit: @huddster2000

The question (Jack Schmidt): can a finite simple group `G` have an element `x` of order `8`
such that `x²` is conjugate to `x⁻²` but `x` is not conjugate to any element of
`{x³, x⁵, x⁷}`? In other words, does this fusion pattern force a normal subgroup of index `2`?

A comment by Noam Elkies gives a non-simple example without a normal subgroup of index `2`
(a direct product of two simple groups); the question for simple groups stays open on the page.
The follow-up question added in an edit (non-simple examples whose Sylow `2`-subgroups have no
proper nontrivial strongly closed subgroups) is not stated here.

Conventions:
* `G` ranges over finite groups in `Type`; simple is Mathlib's `IsSimpleGroup` (a group of prime
  order has no element of order `8`, so only non-abelian simple groups matter).
* `x⁻²` is written `(x ^ 2)⁻¹`, and conjugacy is Mathlib's `IsConj`.
* The source asks a yes/no question; `main` states the affirmative answer (such a simple group
  exists), and a disproof answers no.
-/

namespace OMA.S_mo_156682

/-- Some finite simple group has an element `x` of order `8` with `x ^ 2` conjugate to its
inverse while `x` is conjugate to none of `x ^ 3`, `x ^ 5`, `x ^ 7`. -/
theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), IsSimpleGroup G ∧
      ∃ x : G, orderOf x = 8 ∧ IsConj (x ^ 2) (x ^ 2)⁻¹ ∧
        ¬ IsConj x (x ^ 3) ∧ ¬ IsConj x (x ^ 5) ∧ ¬ IsConj x (x ^ 7) := by
  sorry

end OMA.S_mo_156682
