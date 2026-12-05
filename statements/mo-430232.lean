import Mathlib

/-!
# Corollaries of Kleene's Theorem (Regular Languages)

Source: https://mathoverflow.net/questions/430232
Credit: @marcusbuffett
-/

namespace OMA.S_mo_430232

open scoped BigOperators

/-- Evaluating a word in the given generators. The alphabet is understood
to include generators for inverses, so word evaluation is onto. -/
def evalWord {α G : Type*} [Group G] (letter : α → G) (w : List α) : G :=
  (w.map letter).prod

/-- Anisimov's theorem gives a group-theoretic application of regular language
theory. The word problem of a finitely generated group is regular exactly
when the group is finite. -/
theorem main : ∀ {α G : Type*} [Finite α] [Group G] (letter : α → G),
    Function.Surjective (evalWord letter) →
    (Language.IsRegular {w | evalWord letter w = 1} ↔ Finite G) := by
  sorry

end OMA.S_mo_430232
