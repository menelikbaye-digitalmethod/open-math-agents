import Mathlib

/-!
The question asks for the probability that a word is satisfied by random elements of the symmetric
group. This file states the classical answer for the commutator word: the probability that two
uniformly random elements of a finite group commute is k(G)/|G|, the number of conjugacy classes
divided by the order of the group.

Source: https://mathoverflow.net/questions/78556
-/

namespace OMA.S_mo_78556

/-- The commuting probability of a finite group is k(G)/|G|. -/
theorem main : ∀ (G : Type) [Group G] [Finite G],
    commProb G = (Nat.card (ConjClasses G) : ℚ) / Nat.card G := by
  sorry

end OMA.S_mo_78556
