import Mathlib

/-!
# Upper shadows of union-closed families on three elements
The question cites the bound 2^(n-1) for the number of sets in the upper
shadow outside a union-closed family. This checks that bound for n = 3,
using the definition of upper shadow from the question.

Source: https://mathoverflow.net/questions/284287
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_284287

def shadow (F : Finset (Finset (Fin 3))) : Finset (Finset (Fin 3)) :=
  Finset.univ.filter fun B => ∃ A ∈ F, ∃ x : Fin 3, x ∉ A ∧ B = insert x A

theorem main : ∀ F : Finset (Finset (Fin 3)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (shadow F \ F).card ≤ 4 := by sorry

end OMA.S_mo_284287