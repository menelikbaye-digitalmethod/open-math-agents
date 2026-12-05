import Mathlib

namespace OMA.S_mo_334692

open MeasureTheory Set

noncomputable def trigammaKernel (t : ℝ) : ℝ :=
  (1 - (1+t)*Real.exp (-t)) / (1-Real.exp (-t))^2

noncomputable def trigamma (x : ℝ) : ℝ :=
  (1 + ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) * trigammaKernel t) / x

theorem main : ∀ (k N : ℕ) (α γ : Fin (k+1) → ℝ) (φ : Fin N → Fin (k+1) → ℝ),
    (∀ i, 0 < α i) → (∀ i, 0 < γ i) → (∀ n i, 0 ≤ φ n i) → (∀ n, ∑ i, φ n i = 1) →
    let S := ∑ i, γ i
    let R := fun i => α i + ∑ n, φ n i - γ i
    0 < trigamma S ∧
      ((∀ i, trigamma (γ i) * R i - trigamma S * ∑ j, R j = 0) ↔
       k = 0 ∨ ((∑ j, R j) = 0 ∧ ∀ i, γ i = α i + ∑ n, φ n i)) := by
  sorry

end OMA.S_mo_334692
