import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Fin

/-!
# Card Game Feasibility

Source: https://mathoverflow.net/questions/242773
Credit: @marcusbuffett

There are `N` board locations and `D` cards per color. Reserve one card for
each painted occurrence of a color. Assign each location one distinct card
from the remaining deck, in a color absent from that location's paint set.
-/

namespace OMA.S_mo_242773

open scoped BigOperators

/-- The number of cards of color `c` reserved for the mandatory placements. -/
def used {C N : ℕ} (P : Fin N → Finset (Fin C)) (c : Fin C) : ℕ :=
  (Finset.univ.filter fun i => c ∈ P i).card

/-- The individual unused cards, indexed by color and then within each color. -/
abbrev Spare {C N : ℕ} (D : ℕ) (P : Fin N → Finset (Fin C)) :=
  Σ c : Fin C, Fin (D - used P c)

/-- The colors allowed as an extra card at some location in `s`. -/
noncomputable def eligible {C N : ℕ} (P : Fin N → Finset (Fin C)) (s : Finset (Fin N)) :
    Finset (Fin C) := by
  classical
  exact Finset.univ.filter fun c => ∃ i ∈ s, c ∉ P i

/-- Every subset of locations must jointly have enough eligible spare cards. -/
theorem main : ∀ (C D N : ℕ) (P : Fin N → Finset (Fin C)),
    (∀ c, used P c ≤ D - 1) →
    ((∃ f : Fin N → Spare D P, Function.Injective f ∧ ∀ i, (f i).1 ∉ P i) ↔
      ∀ s : Finset (Fin N), s.card ≤ ∑ c ∈ eligible P s, (D - used P c)) := by
  sorry

end OMA.S_mo_242773
