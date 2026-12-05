import Mathlib

/-!
# Matrices that admit a power that is symmetric

See <https://mathoverflow.net/questions/309660>.

For a real algebraic set, its dimension is the Krull dimension of the coordinate ring
defined by all real polynomials that vanish on the set.
-/

namespace OMA.S_mo_309660

/-- Real coordinate vectors of matrices whose `k`th power is symmetric. -/
def powerSymmetric (n k : ℕ) : Set ((Fin n × Fin n) → ℝ) :=
  {x | ((Matrix.of fun i j => x (i, j)) ^ k).IsSymm}

/-- Dimension of the real algebraic set of matrices whose `k`th power is symmetric. -/
noncomputable def powerSymmetricDim (n k : ℕ) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin n × Fin n) ℝ ⧸
    MvPolynomial.vanishingIdeal ℝ (powerSymmetric n k))

/-- The maximum dimension over integers `k ≥ 2` is `n^2 - n + 1`, attained at `k = n`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      powerSymmetricDim n n = ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) ∧
        ∀ k : ℕ, 2 ≤ k → powerSymmetricDim n k ≤ ((n ^ 2 - n + 1 : ℕ) : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_309660
