import Mathlib

/-!
# The group types of order four

Source: https://mathoverflow.net/questions/164983
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This checks the smallest power-of-two order with two isomorphism
types in the random-group question. Every group of order four is
cyclic or a Klein four-group, and the two alternatives are exclusive.
-/

namespace OMA.S_mo_164983

theorem main : ∀ {G : Type*} [Group G] [Finite G] (h : Nat.card G = 4),
    (IsCyclic G ∨ IsKleinFour G) ∧ ¬(IsCyclic G ∧ IsKleinFour G) := by
  sorry

end OMA.S_mo_164983
