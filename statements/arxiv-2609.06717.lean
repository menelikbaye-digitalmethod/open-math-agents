import Mathlib

namespace OMA.S_arxiv_2609_06717

def Avoids1324 {n : ℕ} (word : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ positions : Fin 4 → Fin n, StrictMono positions ∧
    word (positions 0) < word (positions 2) ∧
    word (positions 2) < word (positions 1) ∧
    word (positions 1) < word (positions 3)

noncomputable def inversions {n : ℕ} (word : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ word ij.2 < word ij.1).card

noncomputable def avoidanceCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun word : Equiv.Perm (Fin n) =>
    Avoids1324 word ∧ inversions word = k).card

/-- The Claesson–Jelínek–Steingrímsson inversion monotonicity conjecture. -/
theorem main :
    ∀ (n k : ℕ), 1 ≤ n → avoidanceCount n k ≤ avoidanceCount (n + 1) k := by
  sorry

end OMA.S_arxiv_2609_06717
