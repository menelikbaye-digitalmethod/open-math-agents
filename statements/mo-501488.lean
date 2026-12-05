import Mathlib

/-!
# Possible cardinalities of a connected Hausdorff topology

Source: https://mathoverflow.net/questions/501488 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: is there an infinite cardinal `kappa` such that whenever `lambda` is a cardinal with
`kappa <= lambda <= 2^kappa`, then there is a topology `tau` on `kappa` such that the space
`(kappa, tau)` is connected and `T_2`, and `|tau| = lambda`? The question has no answer on the
source page.

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* A topology on `kappa` is a topology on a set of cardinality `kappa`; the statement asks, for each
  `lambda` in the range, for a type `X` of cardinality `kappa` with a topology of the required kind.
* `|tau|` is the cardinality of the family of open sets.
* `T_2` is Hausdorff (`T2Space`); connected is `ConnectedSpace`.
-/

namespace OMA.S_mo_501488

open Cardinal

/-- There is an infinite cardinal `κ` such that every cardinal `μ` with `κ ≤ μ ≤ 2 ^ κ` is the
number of open sets of some connected Hausdorff topology on a set of size `κ`. -/
theorem main : ∃ κ : Cardinal.{0}, ℵ₀ ≤ κ ∧ ∀ μ : Cardinal.{0}, κ ≤ μ → μ ≤ 2 ^ κ →
    ∃ (X : Type) (_ : TopologicalSpace X), #X = κ ∧ ConnectedSpace X ∧ T2Space X ∧
      #{s : Set X | IsOpen s} = μ := by
  sorry

end OMA.S_mo_501488
