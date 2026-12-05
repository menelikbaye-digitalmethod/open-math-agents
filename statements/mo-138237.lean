import Mathlib

/-! Source: https://mathoverflow.net/questions/138237 -/

namespace OMA.S_mo_138237

/-- A family of at most k generators is equivalent to a cover of the
incidence relation by k rectangles. Each rectangle has one side in the
vertices and the other in the hyperedges, and contains no nonincidence.
Empty generators or rectangles pad a family of size less than k. This
identifies the minimum generator size with the incidence biclique cover
number. -/
theorem main :
    ∀ {V : Type} (E : Set (Set V)) (k : ℕ),
      (∃ F : Fin k → Set V, ∀ e ∈ E, ∃ I : Set (Fin k), e = ⋃ i ∈ I, F i) ↔
      ∃ L : Fin k → Set V, ∃ R : Fin k → Set E,
        ∀ (x : V) (e : E), x ∈ e.val ↔ ∃ i, x ∈ L i ∧ e ∈ R i := by sorry

end OMA.S_mo_138237
