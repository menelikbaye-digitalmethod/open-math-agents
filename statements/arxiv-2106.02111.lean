import Mathlib

/-!
# Invertibility of the synchronization Jacobian

Ahmed El Alaoui, *Efficient ℤ₂ synchronization on ℤᵈ under symmetry-preserving side
information*, Lemma 8.1.
https://arxiv.org/abs/2106.02111

The Jacobian has one central coordinate and two neighbors per lattice dimension.
For a positive overlap fraction with 2dα < 1 and interpolation parameter 0 ≤ t < 1,
the block matrix with the entries given in Lemma 8.1 is invertible.
-/

namespace OMA.S_arxiv_2106_02111

open Matrix

noncomputable def jacobian (d : ℕ) (α t : ℝ) :
    Matrix (Unit ⊕ Fin (2 * d)) (Unit ⊕ Fin (2 * d)) ℝ :=
  let c := 1 - 2 * (d : ℝ) * α
  let H := 2 * (d : ℝ) - 1 + c * t
  let a := 2 * (d : ℝ) * c ^ 2 * (1 - α * t) / (1 - α)
  let b := α * (1 - c * t)
  let β := α ^ 2 / (1 - α) * H
  let γ := α / (1 - α) * c * H
  Matrix.fromBlocks (fun _ _ => a) (fun _ _ => γ) (fun _ _ => γ)
    (fun i j => if i = j then b else β)

theorem main : ∀ (d : ℕ) (α t : ℝ), 2 ≤ d → 0 < α → 2 * (d : ℝ) * α < 1 →
    0 ≤ t → t < 1 → IsUnit (jacobian d α t) := by
  sorry

end OMA.S_arxiv_2106_02111
