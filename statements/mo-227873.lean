import Mathlib

/-! Source: https://mathoverflow.net/questions/227873 -/

namespace OMA.S_mo_227873

open scoped Matrix.Norms.Frobenius

noncomputable def toleranceRank {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (ε : ℝ) (hε : 0 ≤ ε) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ B : Matrix (Fin m) (Fin n) 𝕜, dist A B ≤ ε ∧ B.rank = k from
      ⟨A.rank, A, by simpa using hε, rfl⟩)

/-- Minimum rank within a tolerance ball recovers exact rank at zero and is stable under perturbation of the matrix. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (m n : ℕ) (A B : Matrix (Fin m) (Fin n) 𝕜)
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ), dist A B ≤ δ →
    toleranceRank A 0 le_rfl = A.rank ∧
    toleranceRank A (ε + δ) (add_nonneg hε hδ) ≤ toleranceRank B ε hε ∧
    toleranceRank B (ε + δ) (add_nonneg hε hδ) ≤ toleranceRank A ε hε := by sorry

end OMA.S_mo_227873
