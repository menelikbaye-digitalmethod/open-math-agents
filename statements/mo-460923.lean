import Mathlib

/-! Source: https://mathoverflow.net/questions/460923 -/

namespace OMA.S_mo_460923

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def InSymmetricSpace {n : ℕ} (M : Mat n) : Prop := M.PosDef ∧ M.det = 1

/-- In the determinant-one positive definite matrix model, congruence by
the inverse square root of M reduces the distance to the identity case.
The eigenvalues after this congruence are the roots of the characteristic
polynomial of M⁻¹ * N, by similarity. -/
noncomputable def distance {n : ℕ} (M N : Mat n) : ℝ :=
  Real.sqrt ((M⁻¹ * N).charpoly.roots.map (fun t => (Real.log t)^2)).sum / 2

theorem main : ∀ (n : ℕ) (A M : Mat n), A.det = 1 → InSymmetricSpace M →
    distance 1 (A * 1 * A.transpose) ≤ distance M (A * M * A.transpose) := by sorry

end OMA.S_mo_460923
