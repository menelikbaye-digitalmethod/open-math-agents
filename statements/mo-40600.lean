import Mathlib

namespace OMA.S_mo_40600

abbrev Vertex := Fin 10

/-- A cover in the partial order encoded by its Boolean order relation. -/
abbrev Covers (r : Vertex → Vertex → Bool) (a b : Vertex) : Prop :=
  r a b = true ∧ a ≠ b ∧
    ¬ ∃ c, r a c = true ∧ r c b = true ∧ c ≠ a ∧ c ≠ b

/-- A bounded graded poset can complete every pair of distinct covers above a
vertex to a diamond and have no two distinct vertices covering the same pair,
yet have two vertices with no join. The gradedness also rules out a covering
edge competing with a saturated chain of length two between the same ranks. -/
theorem main :
    ∃ (r : Vertex → Vertex → Bool) (rank : Vertex → ℕ),
      (∀ a, r a a = true) ∧
      (∀ a b, r a b = true → r b a = true → a = b) ∧
      (∀ a b c, r a b = true → r b c = true → r a c = true) ∧
      (∀ a, r 0 a = true ∧ r a 1 = true) ∧
      (∀ a b, Covers r a b → rank b = rank a + 1) ∧
      (∀ z x y, x ≠ y → Covers r z x → Covers r z y →
        ∃ w, Covers r x w ∧ Covers r y w) ∧
      (∀ a b c d, a ≠ b → c ≠ d →
        Covers r a c → Covers r a d → Covers r b c → ¬ Covers r b d) ∧
      (∃ a b, ∀ j, r a j = true → r b j = true →
        ∃ k, r a k = true ∧ r b k = true ∧ r j k = false) := by
  sorry

end OMA.S_mo_40600
