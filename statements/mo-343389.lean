import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Universal group on $\kappa$ elements

Source: https://mathoverflow.net/questions/343389

The question asks whether there is an infinite cardinal `κ` and a group `U` of
cardinality exactly `κ` such that every group of cardinality exactly `κ` is
isomorphic to a subgroup of `U`. An injective group homomorphism gives such an
isomorphism onto its range. The statement is universe-polymorphic, with all
carriers and the cardinal in the chosen universe.
-/

namespace OMA.S_mo_343389

open Cardinal

universe u

theorem main :
    ∃ κ : Cardinal.{u}, ℵ₀ ≤ κ ∧
      ∃ (U : Type u) (_ : Group U), #U = κ ∧
        ∀ (G : Type u) [Group G], #G = κ →
          ∃ f : G →* U, Function.Injective f := by
  sorry

end OMA.S_mo_343389
