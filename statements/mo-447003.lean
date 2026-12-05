import Mathlib

/-!
# Recovering a Riemannian metric from conformal and volume data

https://mathoverflow.net/questions/447003

This formalizes the positive-definite tangent-space reconstruction in the answer.
The conformal data are supplied through their orthogonality relation, which is
the right-angle part of the angle function. In a coordinate frame the volume
density is a positive number, and its square is the Gram determinant.
-/

namespace OMA.S_mo_447003

theorem main :
    ∀ {d : ℕ}, 0 < d →
    ∀ orthogonal : (Fin d → ℝ) → (Fin d → ℝ) → Prop,
    (∃ A : Matrix (Fin d) (Fin d) ℝ, A.PosDef ∧
      ∀ x y, orthogonal x y ↔ A.toBilin' x y = 0) →
    ∀ volumeDensity : ℝ, 0 < volumeDensity →
    ∃! G : Matrix (Fin d) (Fin d) ℝ, G.PosDef ∧
      G.det = volumeDensity ^ 2 ∧
      ∀ x y, orthogonal x y ↔ G.toBilin' x y = 0 := by
  sorry

end OMA.S_mo_447003
