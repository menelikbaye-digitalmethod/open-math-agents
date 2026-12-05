import Mathlib

/-!
# A left normalization and a separated matrix inequality

Source: https://mathoverflow.net/questions/187636
Credit: @marcusbuffett

Use the invertible left transformation tI, with t determined by the sum
K of all squared entries of C. The second bound is the separated quadratic
form estimate: taking u = Mᵀx and v = Nx bounds MCN + (MCN)ᵀ above by
εMMᵀ + (K/ε)NᵀN, and the same Q may be added to both sides.
-/

namespace OMA.S_mo_187636

open Matrix

theorem main : ∀ (p n : ℕ) (C : Matrix (Fin p) (Fin n) ℝ), C.rank = p →
    let K := ∑ i, ∑ j, (C i j)^2
    let t := (Real.sqrt (1 + K))⁻¹
    let E := (t • (1 : Matrix (Fin p) (Fin p) ℝ)) * C
    (0 < t ∧ (1 - E.transpose * E).PosSemidef) ∧
    ∀ (u : Fin p → ℝ) (v : Fin n → ℝ) (e : ℝ), 0 < e →
      2 * (u ⬝ᵥ (C *ᵥ v)) ≤ e * (u ⬝ᵥ u) + (K/e) * (v ⬝ᵥ v) := by sorry

end OMA.S_mo_187636
