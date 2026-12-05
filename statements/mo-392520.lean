import Mathlib

/-!
# Partial orders on natural-number vectors compatible with addition

Source: https://mathoverflow.net/questions/392520
Credit: @marcusbuffett

The author asks for a classification or for nontrivial examples. We state the
examples alternative in every dimension at least two. In these examples an
inequality can hold after a common translation and fail before it. Lexicographic
orders and orders defined by testing scalar products of differences both
reflect inequalities under translation.
-/
namespace OMA.S_mo_392520

theorem main : ∀ n : ℕ, ∃ P : PartialOrder (Fin (n + 2) → ℕ),
    (∀ a, P.le 0 a) ∧
    (∀ a b c d, P.le a b → P.le c d → P.le (a + c) (b + d)) ∧
    ∃ a b c, P.le (a + c) (b + c) ∧ ¬ P.le a b := by sorry

end OMA.S_mo_392520
