import Mathlib.Topology.UnitInterval

/-!
# Is this property a new large cardinal notion?

Source: https://mathoverflow.net/questions/249370
Credit: @yhay81

The question introduces `κ`-distributive `κ`-complete lattices and uses a result stating that
every such lattice has a `κ`-prime filter. A comment on the question replies: the interval
`[0, 1]` is a completely distributive lattice, but `[0, 1]` has no completely prime complete
filters; for such a result to be correct one needs extra conditions.

The comment's fact about `[0, 1]` is stated here, for Mathlib's `unitInterval` with its order
(a complete linear order, hence a completely distributive lattice). A completely prime complete
filter is taken to be a subset `F` that is upward closed, closed under arbitrary meets (so
`1 ∈ F`), proper (`0 ∉ F`), and completely prime: whenever the join of a family `S` lies in `F`,
some member of `S` lies in `F`. The claim is that no such `F` exists.

Not stated here: the question's lattice-theoretic distributivity condition (which the question's
author says is stronger than complete distributivity), the large cardinal notions, and whether
the result quoted in the question holds under extra conditions.
-/

namespace OMA.S_mo_249370

open unitInterval

/-- `F` is a proper, completely prime, complete filter of the lattice `[0, 1]`. -/
def IsCompletePrimeFilter (F : Set unitInterval) : Prop :=
  (∀ a b : unitInterval, a ≤ b → a ∈ F → b ∈ F) ∧ (∀ S ⊆ F, sInf S ∈ F) ∧ (⊥ : unitInterval) ∉ F ∧
    ∀ S : Set unitInterval, sSup S ∈ F → ∃ s ∈ S, s ∈ F

/-- `[0, 1]` has no proper completely prime complete filter. -/
theorem main : ¬ ∃ F : Set unitInterval, IsCompletePrimeFilter F := by
  sorry

end OMA.S_mo_249370
