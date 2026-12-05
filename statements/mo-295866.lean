import Mathlib
/-! # Finding similarities and differences of a set of matrices
https://mathoverflow.net/questions/295866

Pairwise classification under orthogonal changes of coordinates, by the full characteristic polynomial (hence retaining multiplicities). -/
namespace OMA.S_mo_295866
theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.PosSemidef → B.PosSemidef →
    ((∃ U : Matrix.unitaryGroup (Fin n) ℝ, B = Unitary.conjStarAlgAut ℝ _ U A) ↔ A.charpoly = B.charpoly) := by sorry
end OMA.S_mo_295866
