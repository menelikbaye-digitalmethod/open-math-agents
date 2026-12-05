import Mathlib

/-!
# Replacing selected eigenvalues of a positive definite matrix

Source: https://mathoverflow.net/questions/383132

Replace the estimated eigenvalues in the selected nonempty cluster by their arithmetic mean,
while keeping the original orthonormal eigenvectors. The resulting matrix remains positive
definite. The squared Frobenius distance is the sum of squared changes to the eigenvalues.
-/

namespace OMA.S_mo_383132

open Matrix Unitary
open scoped BigOperators

noncomputable def pooled {n : ℕ} (s : Finset (Fin n)) (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ s then (∑ j ∈ s, a j) / s.card else a i

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
      (s : Finset (Fin n)), s.Nonempty →
      let h := hA.isHermitian
      let U := h.eigenvectorUnitary
      let d := pooled s h.eigenvalues
      let B := conjStarAlgAut ℝ _ U (diagonal d)
      B.PosDef ∧
        (∀ i ∈ s, ∀ j ∈ s, d i = d j) ∧
        ((B - A) * (B - A)).trace = ∑ i, (d i - h.eigenvalues i)^2 := by
  sorry

end OMA.S_mo_383132
