import Mathlib

namespace OMA.S_mo_487846

def choices (m n k : ℕ) :=
  Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin m)).powersetCard k)

noncomputable def success (m n k : ℕ) := by
  classical
  exact (choices m n k).filter
    (fun a => ∀ i, ∃ x ∈ a i, ∀ j, j ≠ i → x ∉ a j)

/-- For independent uniform choices of k-element subsets, the probability that every person owns a private position is bounded by counting injective assignments of private positions. -/
theorem main :
    ∀ m n k : ℕ, k ≤ m →
      ((success m n k).card : ℚ) / (choices m n k).card ≤
        (m.descFactorial n * ((m - n).choose (k - 1)) ^ n : ℕ) /
          ((m.choose k : ℚ) ^ n) := by sorry

end OMA.S_mo_487846
