import Mathlib

/-!
# Convergence criterion for sums of POD weights

Source: https://arxiv.org/abs/2512.13068 (Sharp convergence bounds for sums of POD and SPOD weights)

The paper establishes that for a nonnegative sequence (Υ_j), the sum over finite subsets v of
the index set of |v|! m^|v| ∏_{j ∈ v} Υ_j is finite for every m > 0 if and only if ∑_j Υ_j is
finite. The paper indexes the sequence by j ≥ 1; here the index set is ℕ (starting at 0), which
only shifts the indices. Finiteness of a sum of nonnegative terms is expressed by `Summable`.
-/

namespace OMA.S_arxiv_2512_13068

theorem main : ∀ Υ : ℕ → ℝ, (∀ j, 0 ≤ Υ j) →
    ((∀ m : ℝ, 0 < m →
        Summable (fun v : Finset ℕ => (v.card.factorial : ℝ) * m ^ v.card * ∏ j ∈ v, Υ j)) ↔
      Summable Υ) := by
  sorry

end OMA.S_arxiv_2512_13068
