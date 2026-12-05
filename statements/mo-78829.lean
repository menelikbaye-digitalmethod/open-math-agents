import Mathlib

/-!
# The S₁ relation on three vertices
The question states that the minimum number of edges of an asymmetric
relation with property S₁ is n. This is the n = 3 case: every such relation
has at least three edges, and one with exactly three edges exists.

Source: https://mathoverflow.net/questions/78829
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_78829

def admissible (E : Finset (Fin 3 × Fin 3)) : Prop :=
  (∀ p ∈ E, (p.2,p.1) ∉ E) ∧ (∀ x : Fin 3, ∃ y : Fin 3, (x,y) ∈ E)

theorem main : (∀ E : Finset (Fin 3 × Fin 3), admissible E → 3 ≤ E.card) ∧
    (∃ E : Finset (Fin 3 × Fin 3), admissible E ∧ E.card = 3) := by sorry

end OMA.S_mo_78829