import Mathlib

/-!
# Orthogonal equivariance of empirical center-outward ranks and signs

Marc Hallin, Daniel Hlubinka, and Šárka Hudecová,
*Fully distribution-free center-outward rank tests for multiple-output regression and MANOVA*,
Proposition 2.2(ii)–(iii).
https://arxiv.org/abs/2007.15496

An empirical center-outward assignment minimizes total squared Euclidean distance to the grid.
Rotating both the observations and the grid, and translating the observations, transports
the minimizing assignments. The ranks and the pairwise inner products of the signs agree.
-/

namespace OMA.S_arxiv_2007_15496

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsAssignment {n d : ℕ} (z grid : Fin n → Point d) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ q : Equiv.Perm (Fin n),
    (∑ i, dist (z i) (grid (p i)) ^ 2) ≤ ∑ i, dist (z i) (grid (q i)) ^ 2

noncomputable def rank {d : ℕ} (nR : ℕ) (v : Point d) : ℝ := (nR + 1 : ℝ) * ‖v‖

noncomputable def direction {d : ℕ} (v : Point d) : Point d := ‖v‖⁻¹ • v

theorem main :
    ∀ (n d nR : ℕ) (z grid : Fin n → Point d) (μ : Point d)
      (O : Point d ≃ₗᵢ[ℝ] Point d) (p : Equiv.Perm (Fin n)),
      (IsAssignment (fun i ↦ μ + O (z i)) (fun i ↦ O (grid i)) p ↔ IsAssignment z grid p) ∧
      (∀ i, rank nR (O (grid (p i))) = rank nR (grid (p i))) ∧
      ∀ i j, inner ℝ (direction (O (grid (p i)))) (direction (O (grid (p j)))) =
        inner ℝ (direction (grid (p i))) (direction (grid (p j))) := by
  sorry

end OMA.S_arxiv_2007_15496
