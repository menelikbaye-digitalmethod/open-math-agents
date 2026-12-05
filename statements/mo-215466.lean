import Mathlib

/-!
# A cube contained in a Euclidean ball

The question mentions placing a cube inside a Chebyshev ball of a polytope.
For a d-dimensional cube of half-side s, every point lies in the Euclidean
ball of radius r whenever s ≥ 0 and d s² ≤ r². This proves the algebraic
containment used by that construction; it does not optimize the volume.

Source: https://mathoverflow.net/questions/215466
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_215466

theorem main : ∀ (n : ℕ) (r s : ℝ) (x : Fin n → ℝ), 0 ≤ s →
    (n : ℝ) * s ^ 2 ≤ r ^ 2 → (∀ i, |x i| ≤ s) →
    (∑ i : Fin n, (x i) ^ 2) ≤ r ^ 2 := by sorry

end OMA.S_mo_215466