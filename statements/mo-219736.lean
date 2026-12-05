import Mathlib

/-!
# A meager subgroup of the real line, which cannot be covered by countably many closed subsets
of measure zero?

Source: https://mathoverflow.net/questions/219736 (Taras Banakh, CC BY-SA 3.0).
Credit: @jeremyfo

The source: is there a ZFC-example of a subgroup `H` of the real line `ℝ` such that `H` is
meager, has zero Lebesgue measure, but cannot be covered by countably many closed subsets of
measure zero in `ℝ`?

`main` states that such a subgroup exists, as the question is asked. A negative answer is a
proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A subgroup of the real line is an additive subgroup of `ℝ`.
* Meager is Mathlib's `IsMeagre`: contained in a countable union of nowhere dense sets.
* ZFC-example: `main` is the existence statement in Lean with its standard axioms, with no
  set-theoretic hypothesis added. The source lists hypotheses under which such subgroups
  exist.
-/

namespace OMA.S_mo_219736

open MeasureTheory

theorem main :
    ∃ H : AddSubgroup ℝ,
      IsMeagre (H : Set ℝ) ∧ volume (H : Set ℝ) = 0 ∧
      ¬ ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n) ∧ volume (F n) = 0) ∧
        (H : Set ℝ) ⊆ ⋃ n, F n := by
  sorry

end OMA.S_mo_219736
