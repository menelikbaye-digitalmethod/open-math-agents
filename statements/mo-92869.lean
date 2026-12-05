import Mathlib

/-! Source: https://mathoverflow.net/questions/92869 -/

namespace OMA.S_mo_92869

open SimpleGraph
open scoped BigOperators

/-- Degree and order tests for vertex-transitive self-complementary graphs. -/
theorem main : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v w, ∃ e : G ≃g G, e v = w) → Nonempty (G ≃g Gᶜ) →
    (Fintype.card V = 0 ∨ Fintype.card V % 4 = 1) ∧
    ∀ v, 2 * G.degree v + 1 = Fintype.card V := by sorry

end OMA.S_mo_92869
