import Mathlib.Order.CompleteBooleanAlgebra

/-!
# C.c.-ness of a forcing notion based on an atomless complete Boolean algebra

Source: https://mathoverflow.net/questions/312838
Credit: @yhay81

The question defines a forcing notion from an atomless complete Boolean algebra `𝔹` and asks
about its chain condition. In the comments, Monroe Eskew answers a remark on closure: a
complete Boolean algebra is never countably closed (as a forcing, ordered by `≤` on its nonzero
elements), since from a countable maximal antichain `{b_n}` the elements
`a_n = ⋁_{m ≥ n} b_m` form a descending chain with no (nonzero) lower bound.

That claim is stated here for every nontrivial atomless complete Boolean algebra: there is a
strictly decreasing sequence `a_0 > a_1 > ⋯` of nonzero elements with no nonzero lower bound.
Atomless means that below every nonzero element there is a strictly smaller nonzero one; the
algebra is assumed nontrivial (`⊥ ≠ ⊤`), otherwise it has no nonzero elements at all.

Not stated here: the question's forcing notion `ℙ` and its chain condition.
-/

namespace OMA.S_mo_312838

/-- An atomless complete Boolean algebra has a strictly decreasing sequence of nonzero elements
with no nonzero lower bound, so its nonzero elements do not form a countably closed forcing. -/
theorem main :
    ∀ (B : Type) [CompleteBooleanAlgebra B] [Nontrivial B],
      (∀ x : B, x ≠ ⊥ → ∃ y, ⊥ < y ∧ y < x) →
        ∃ a : ℕ → B, StrictAnti a ∧ (∀ n, a n ≠ ⊥) ∧ ∀ c : B, (∀ n, c ≤ a n) → c = ⊥ := by
  sorry

end OMA.S_mo_312838
