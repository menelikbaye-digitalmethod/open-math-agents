import Mathlib

/-! Source: https://mathoverflow.net/questions/208109 -/

namespace OMA.S_mo_208109

open Matrix

noncomputable def D {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ := of fun i j => dist (x i) (x j)

noncomputable def H {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ := of fun i j => dist (x i) (x j)^2

/-- The two spectra obey dimension-dependent bounds relating their
second moments. The squared eigenvalue moment of the distance matrix
also equals the sum of the entries of the squared distance matrix. -/
theorem main : ∀ (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)),
    ∃ (hD : (D x).IsHermitian) (hH : (H x).IsHermitian),
      let sD := ∑ i, (hD.eigenvalues i)^2
      let sH := ∑ i, (hH.eigenvalues i)^2
      sD = ∑ i, ∑ j, H x i j ∧
      sH ≤ sD^2 ∧ sD^2 ≤ (n : ℝ)^2 * sH := by sorry

end OMA.S_mo_208109
