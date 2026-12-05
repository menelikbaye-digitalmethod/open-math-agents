import Mathlib

/-! # Ellipticity of the Kazdan–Warner perturbed scalar curvature operator
https://mathoverflow.net/questions/294162

Pointwise principal symbols in a background-orthonormal coframe adapted to the nonzero covector ξ = r e₀. H is the inverse perturbed metric in that coframe. The scalar symbol of the composite is the contraction of the scalar-curvature symbol at H with the adjoint symbol at the background metric. -/
namespace OMA.S_mo_294162

noncomputable def adjSym {n : ℕ} (r : ℝ) (i j : Fin (n+2)) : ℝ :=
  if i = j ∧ i ≠ 0 then -r^2 else 0

noncomputable def scalSym {n : ℕ} (H : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (r : ℝ)
    (k : Fin (n+2) → Fin (n+2) → ℝ) : ℝ :=
  ∑ i, ∑ j, (r^2 * (H i 0 * H j 0 - H 0 0 * H i j)) * k i j

theorem main : ∀ (n : ℕ) (H : Matrix (Fin (n+2)) (Fin (n+2)) ℝ), H.PosDef →
    ∀ r : ℝ, r ≠ 0 → 0 < scalSym H r (adjSym r) := by sorry
end OMA.S_mo_294162
