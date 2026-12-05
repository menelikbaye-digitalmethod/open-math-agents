import Mathlib

/-!
# Average size in a union-closed family
The question cites a lower bound for the total size of members of a
union-closed family. This is the case of four distinct subsets of a
three-element set: the stated bound is 4 because log₂(4) = 2.

Source: https://mathoverflow.net/questions/415868
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_415868

theorem main : ∀ A : Finset (Finset (Fin 3)), A.card = 4 →
    (∀ x ∈ A, ∀ y ∈ A, x ∪ y ∈ A) → 4 ≤ ∑ x ∈ A, x.card := by sorry

end OMA.S_mo_415868