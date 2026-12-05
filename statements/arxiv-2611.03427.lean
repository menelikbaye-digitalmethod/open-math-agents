import Mathlib

namespace OMA.S_arxiv_2611_03427

open scoped BigOperators

/-- Hollom's Question 4.1 on uniformly bounded signed prefixes after permutation. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ i, ‖v i‖ ≤ 1) →
        ∃ (order : Equiv.Perm (Fin n)) (sign : Fin n → ℝ),
          (∀ i, sign i = -1 ∨ sign i = 1) ∧
          ∀ k ≤ n, ∀ j : Fin d,
            |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
              sign i * v (order i) j| ≤ C := by
  sorry

end OMA.S_arxiv_2611_03427
