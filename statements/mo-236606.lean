import Mathlib

/-!
# A smaller secular determinant for a diagonal perturbation with two levels

Source: https://mathoverflow.net/questions/236606
Credit: @marcusbuffett
-/

namespace OMA.S_mo_236606

open Matrix Polynomial

noncomputable section

abbrev Index (m r : ℕ) := Fin m ⊕ Fin r

/-- The characteristic polynomial can be evaluated by a determinant of size
equal to the multiplicity of the second level, using only the given
eigenvalues and eigenvectors. The formula holds away from the finitely many
poles, so it determines the whole polynomial, including roots at the poles.
It applies for any gap, including a large gap. -/
theorem main :
    ∀ (m r : ℕ) (Q : Matrix (Index m r) (Index m r) ℝ) (a : Index m r → ℝ)
      (d₁ d₂ t : ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → (∀ i, 0 < a i) → d₁ < d₂ →
      (∀ i, t - d₁ - a i ≠ 0) →
      let A := Q * diagonal a * Qᵀ
      let D := fromBlocks (d₁ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
        (d₂ • (1 : Matrix (Fin r) (Fin r) ℝ))
      let U := fromRows (0 : Matrix (Fin m) (Fin r) ℝ) (1 : Matrix (Fin r) (Fin r) ℝ)
      let W := Qᵀ * U
      let l := fun i => t - d₁ - a i
      (A + D).charpoly.eval t = (∏ i, l i) *
        det (1 - (d₂-d₁) • (Wᵀ * diagonal (fun i => (l i)⁻¹) * W)) := by
  sorry

end
end OMA.S_mo_236606
