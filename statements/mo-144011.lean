import Mathlib

open Matrix

namespace OMA.S_mo_144011

-- Source https://mathoverflow.net/questions/144011.
-- For real matrices, equal absolute minors are characterized by vanishing cofactors,
-- a scaled sign matrix inverse, or sign vectors in both nullspaces.
theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ),
    (∀ i j k l : Fin (n+1),
      |(A.submatrix i.succAbove j.succAbove).det| =
      |(A.submatrix k.succAbove l.succAbove).det|) ↔
    (A.adjugate = 0 ∨
      (∃ (S : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (c : ℝ),
        c ≠ 0 ∧ (∀ i j, |S i j| = 1) ∧ A * S = c • 1) ∨
      (∃ u v : Fin (n+1) → ℝ, (∀ i, |u i| = 1) ∧ (∀ i, |v i| = 1) ∧
        A *ᵥ u = 0 ∧ Aᵀ *ᵥ v = 0)) := by sorry

end OMA.S_mo_144011
