import Mathlib

namespace OMA.S_mo_78166

open Filter Topology

noncomputable def givens {n : ℕ} (i j : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos θ - 1) • (Matrix.single i i 1 + Matrix.single j j 1) +
    Real.sin θ • (Matrix.single i j 1 - Matrix.single j i 1)

noncomputable def rotationProduct {n t : ℕ} (w : Fin t → Fin n × Fin n)
    (θ : Fin t → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (List.ofFn fun k => givens (w k).1 (w k).2 (θ k)).prod

/-- Source: https://mathoverflow.net/questions/78166.
Does local surjectivity at the identity imply global surjectivity onto SO(n)
for a fixed word of Givens rotations? -/
theorem main :
    ∀ (n t : ℕ) (w : Fin t → Fin n × Fin n), (∀ k, (w k).1 < (w k).2) →
      (Filter.map (rotationProduct w) (𝓝 0) =
        𝓝[↑(Matrix.specialOrthogonalGroup (Fin n) ℝ)] 1) →
      ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ θ, rotationProduct w θ = Q := by
  sorry

end OMA.S_mo_78166
