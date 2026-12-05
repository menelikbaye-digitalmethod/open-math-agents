import Mathlib

/-! Source: https://mathoverflow.net/questions/346449 -/

namespace OMA.S_mo_346449

open Matrix

noncomputable def leastEigenvalue {k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) : ℝ :=
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  (Finset.univ.image hM.eigenvalues).min' (Finset.univ_nonempty.image _)

def schurHermitian {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin m) (Fin n) ℝ) :
    (B * A⁻¹ * Bᵀ).IsHermitian := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_mul_conjTranspose B hA.isHermitian.inv

/-- The mean eigenvalue of the Schur complement gives a sufficient test for its least eigenvalue to be at most that of the positive definite block. -/
theorem main : ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m ≤ n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
      (hA : A.PosDef), B.rank = m →
    (B * A⁻¹ * Bᵀ).trace / m ≤ leastEigenvalue hn hA.isHermitian →
    leastEigenvalue hm (schurHermitian hA B) ≤ leastEigenvalue hn hA.isHermitian := by sorry

end OMA.S_mo_346449
