import Mathlib

/-! Source: https://mathoverflow.net/questions/315477 -/

namespace OMA.S_mo_315477

abbrev Grid (m n : ℕ) := Fin (m + 2) × Fin (n + 2)

def Adjacent {m n : ℕ} (x y : Grid m n) : Prop :=
  (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

noncomputable def evenSubsets (m n k : ℕ) : Finset (Finset (Grid m n)) := by
  classical
  exact ((Finset.univ : Finset (Grid m n)).powersetCard k).filter fun s =>
    ∀ x ∈ s, Even (s.filter (Adjacent x)).card

/-- An upper bound for induced all-even subgraphs of size k+2 in a
rectangular grid with both side lengths at least two. The subtracted term
counts both ways to select the corner and exactly one of its neighbors. -/
theorem main : ∀ m n k : ℕ,
    (evenSubsets m n (k + 2)).card ≤
      Nat.choose ((m + 2) * (n + 2)) (k + 2) -
        2 * Nat.choose ((m + 2) * (n + 2) - 3) k := by sorry

end OMA.S_mo_315477
