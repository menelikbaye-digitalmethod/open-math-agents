import Mathlib

/-!
# Stability of two polynomials in a phase-weighted sum

One fixed pair gives a counterexample at every phase on the unit circle. The leading coefficient stays nonzero, so the degree never drops when the phase varies.

Source: https://mathoverflow.net/questions/397507
Credit: @marcusbuffett
-/

namespace OMA.S_mo_397507

def value {n : ℕ} (a : Fin (n+1) → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (a i : ℂ) * z^i.val

theorem main : ∃ n : ℕ, ∃ a b : Fin (n+1) → ℝ,
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i) ∧ (∃ z : ℂ, 0 < z.re ∧ value a z = 0) ∧
    ∀ u : ℂ, ‖u‖ = 1 →
      (a (Fin.last n) : ℂ) + u * (b (Fin.last n) : ℂ) ≠ 0 ∧
      ∀ z : ℂ, value a z + u * value b z = 0 → z.re ≤ 0 := by sorry

end OMA.S_mo_397507
