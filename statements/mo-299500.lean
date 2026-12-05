import Mathlib

namespace OMA.S_mo_299500

abbrev Ambient (n : ℕ) := ZMod 2 × (Fin n → ZMod 2)

/-- Vertices are nonzero binary vectors. Edges are the noncollinear triples. -/
def IsClique {n : ℕ} (s : Finset (Ambient n)) : Prop :=
  (0 : Ambient n) ∉ s ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    x ≠ y → x ≠ z → y ≠ z → x + y ≠ z

theorem main : ∀ n : ℕ, IsGreatest {k : ℕ | ∃ s : Finset (Ambient n),
    IsClique s ∧ s.card = k} (2 ^ n) := by
  sorry

end OMA.S_mo_299500
