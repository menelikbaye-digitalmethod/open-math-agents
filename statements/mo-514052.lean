import Mathlib

/-!
# A weighted Descartes relation for four circles

Source: https://mathoverflow.net/questions/514052

The inversive-distance matrix of four circles, including diagonal
entries equal to one, is the degree matrix minus the weighted graph
Laplacian for the weights in the question. Its inverse, when it
exists, gives the quadratic form that annihilates the curvature
vector. For four pairwise externally tangent circles this recovers
the ordinary shifted Laplacian of the complete graph.
-/

open Matrix

namespace OMA.S_mo_514052

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def weight (x y r : Fin 4 → ℝ) : Mat :=
  fun i j => (r i ^ 2 + r j ^ 2 - ((x i - x j) ^ 2 + (y i - y j) ^ 2)) /
    (2 * r i * r j)

noncomputable def degree (W : Mat) : Mat := diagonal (fun i => ∑ j, W i j)

noncomputable def laplacian (W : Mat) : Mat := degree W - W

noncomputable def curvature (r : Fin 4 → ℝ) (i : Fin 4) : ℝ := (r i)⁻¹

noncomputable def completeLaplacian : Mat := fun i j => if i = j then 3 else -1

theorem main : ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    let W := weight x y r
    let k := curvature r
    (W.det ≠ 0 → dotProduct k ((degree W - laplacian W)⁻¹ *ᵥ k) = 0) ∧
    ((∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) →
      dotProduct k ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ k) = 0) := by
  sorry

end OMA.S_mo_514052
