import Mathlib

/-!
# Maximizing the Gaussian integral over the tail cutoff index

Source: https://mathoverflow.net/questions/218849

The author clarified that the goal is to find the index maximizing the
integral for a fixed vector c. The allowed domains increase with the index.
The largest index always maximizes the integral, and with a positive cutoff
the maximizer is unique whenever earlier integrals are finite. The values
are extended nonnegative integrals so the statement also covers degenerate
quadratic forms for which an integral can diverge.
-/

namespace OMA.S_mo_218849

open MeasureTheory
open scoped ENNReal BigOperators

abbrev XIndex (m n : ℕ) := Fin m × Fin (n + 1)
abbrev Sample (m n : ℕ) := (XIndex m n → ℂ) × (Fin (n + 1) → ℂ)

noncomputable def tailSq {n : ℕ} (τ : Fin (n + 1)) (h : Fin (n + 1) → ℂ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => τ ≤ j), ‖h j‖ ^ 2

def domain {m n : ℕ} (ε : ℝ) (τ : Fin (n + 1)) : Set (Sample m n) :=
  {p | tailSq τ p.2 < ε}

noncomputable def gaussianWeight {m n : ℕ} (c : Fin m → ℂ) (σ : Fin (n + 1) → ℝ)
    (C : Matrix (XIndex m n) (XIndex m n) ℂ) (p : Sample m n) : ℝ≥0∞ :=
  let error := ∑ i, ‖c i - ∑ j, p.1 (i, j) * p.2 j‖ ^ 2
  let hEnergy := ∑ j, σ j * ‖p.2 j‖ ^ 2
  let xEnergy := (∑ i, ∑ j, star (p.1 i) * C i j * p.1 j).re
  ENNReal.ofReal (Real.exp (-(error + hEnergy + xEnergy) / 2))

noncomputable def cutoffValue {m n : ℕ} (c : Fin m → ℂ) (σ : Fin (n + 1) → ℝ)
    (C : Matrix (XIndex m n) (XIndex m n) ℂ) (ε : ℝ) (τ : Fin (n + 1)) : ℝ≥0∞ :=
  ∫⁻ p in domain (m := m) ε τ, gaussianWeight c σ C p ∂volume

theorem main : ∀ (m n : ℕ) (c : Fin m → ℂ) (σ : Fin (n + 1) → ℝ)
    (C : Matrix (XIndex m n) (XIndex m n) ℂ) (ε : ℝ),
    Monotone (cutoffValue c σ C ε) ∧
    (∀ τ, cutoffValue c σ C ε τ ≤ cutoffValue c σ C ε (Fin.last n)) ∧
    (∀ τ υ : Fin (n + 1), τ < υ → 0 < ε → cutoffValue c σ C ε τ ≠ ∞ →
      cutoffValue c σ C ε τ < cutoffValue c σ C ε υ) := by
  sorry

end OMA.S_mo_218849
