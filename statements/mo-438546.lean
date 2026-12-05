import Mathlib

/-!
# Identity words and elimination for matrix products

The identity indices in the question are closed under concatenation. Deleting
an identity substring preserves the value of any matrix word, and therefore
preserves whether it is an identity word. The question asks further about a
finite characterization of the resulting monoid, which is not addressed here.

Source: https://mathoverflow.net/questions/438546
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_438546

theorem main : ∀ (n d : ℕ) (M : Fin n → Matrix (Fin d) (Fin d) ℂ)
  (a b x y : List (Fin n)),
  (a.map M).prod = 1 → (b.map M).prod = 1 →
  ((a ++ b).map M).prod = 1 ∧
  ((x ++ a ++ y).map M).prod = ((x ++ y).map M).prod := by sorry

end OMA.S_mo_438546