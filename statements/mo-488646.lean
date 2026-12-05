import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Real.Sqrt

/-!
# Attainment in rank-one least squares

https://mathoverflow.net/questions/488646

The attainment question for the displayed least-squares minimum, with the
strict dimension inequalities, full row rank and exact rank-one constraint.
-/

namespace OMA.S_mo_488646

open Matrix

noncomputable def loss {n m : ℕ} (A : Matrix (Fin m) (Fin n × Fin n) ℝ)
    (y : Fin m → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, (y i - (A *ᵥ X.vec) i) ^ 2

theorem main :
    ∀ (n m : ℕ), n < m → m < n ^ 2 →
      ∀ (A : Matrix (Fin m) (Fin n × Fin n) ℝ), A.rank = m →
        ∀ y : Fin m → ℝ, ∃ X : Matrix (Fin n) (Fin n) ℝ,
          X.rank = 1 ∧ ∀ Y : Matrix (Fin n) (Fin n) ℝ,
            Y.rank = 1 → loss A y X ≤ loss A y Y := by
  sorry

end OMA.S_mo_488646
