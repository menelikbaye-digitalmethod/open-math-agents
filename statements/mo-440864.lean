import Mathlib

/-!
# A whole-space maximum principle with an exponential growth bound

Source: https://mathoverflow.net/questions/440864
Credit: @dzako

The exponent uses the sum of the absolute values of the coordinates. The
Laplacian below is the sum of ordinary second derivatives along the coordinate
lines, with all other coordinates held fixed.
-/

namespace OMA.S_mo_440864

noncomputable def laplacian {N : ℕ} (u : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i, deriv (deriv (fun t : ℝ => u (x + Pi.single i t))) 0

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ a₁ δ C : ℝ,
      a₁ < 1 → 0 ≤ δ → δ ≤ Real.sqrt (1 - a₁) / 2 → 0 < C →
      ∀ u : (Fin N → ℝ) → ℝ, ContDiff ℝ 2 u →
        (∀ x, u x ≤ C * Real.exp (δ * ∑ i, |x i|)) →
        (∀ x, -laplacian u x + u x ≤ 0) →
        ∀ x, u x ≤ 0 := by
  sorry

end OMA.S_mo_440864
