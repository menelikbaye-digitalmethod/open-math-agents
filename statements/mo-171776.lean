import Mathlib

/-!
# Two-relator products of cyclic groups

Source: https://mathoverflow.net/questions/171776

The question asks for the existence of a threshold for the number of factors.
The comment mentions five as a conjectured threshold.
-/

namespace OMA.S_mo_171776

/-- Present the free product of the specified nontrivial cyclic groups, with
two additional relators. A factor order of zero denotes an infinite cyclic
factor, since its power relator is the identity word. -/
abbrev TwoRelatorProduct {n : ℕ} (orders : Fin n → ℕ)
    (r s : FreeGroup (Fin n)) :=
  PresentedGroup
    (Set.range (fun i : Fin n => FreeGroup.of i ^ orders i) ∪ {r, s})

theorem main :
    ∃ threshold : ℕ, ∀ n : ℕ, threshold ≤ n →
      ∀ orders : Fin n → ℕ, (∀ i, orders i ≠ 1) →
      ∀ r s : FreeGroup (Fin n), Nontrivial (TwoRelatorProduct orders r s) := by
  sorry

end OMA.S_mo_171776
