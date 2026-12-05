import Mathlib

/-!
# An affine iteration of decay exponents is increasing and crosses every admissible level

Source: https://arxiv.org/abs/2510.08947, Lemma 4.4 (Huyuan Chen, Bobo Hua and Feng Zhou,
"On positive solutions of Lane-Emden equations on the integer lattice graphs")

Let d ≥ 3 be an integer, α < 2 and 0 < q < (d - α)/(d - 2). Define the sequence τ by
τ_0 = 2 - d and τ_{j+1} = τ_j q + 2 - α for all j ≥ 0. Then j ↦ τ_j is strictly increasing.
Moreover, for every level t > τ_0 when q ≥ 1, and for every level t in the open interval
(τ_0, (2 - α)/(1 - q)) when q < 1, there is an index j_0 with τ_{j_0} ≥ t and τ_{j_0 - 1} < t.

Modelling notes. The sequence is given as a function τ : ℕ → ℝ satisfying the initial condition
and the recursion for every index. The index j_0 is required to be at least 1, so that j_0 - 1
is a genuine index (this is how the paper's proof produces it). The two cases on q are merged
into one hypothesis: the upper bound on the level t is only imposed when q < 1.

This is the lemma that drives the bootstrap in the paper's nonexistence argument on the whole
lattice; the nonexistence and existence theorems of the paper are not stated here.
-/

namespace OMA.S_arxiv_2510_08947

theorem main : ∀ (d : ℕ) (α q : ℝ) (τ : ℕ → ℝ), 3 ≤ d → α < 2 → 0 < q →
    q < ((d : ℝ) - α) / ((d : ℝ) - 2) →
    τ 0 = 2 - (d : ℝ) → (∀ j : ℕ, τ (j + 1) = τ j * q + 2 - α) →
    StrictMono τ ∧
      ∀ t : ℝ, τ 0 < t → (q < 1 → t < (2 - α) / (1 - q)) →
        ∃ j₀ : ℕ, 1 ≤ j₀ ∧ t ≤ τ j₀ ∧ τ (j₀ - 1) < t := by
  sorry

end OMA.S_arxiv_2510_08947
