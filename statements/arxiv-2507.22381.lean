import Mathlib

/-!
# Harmonic oscillator SWKB quantization integral

Yuta Nasuda, *Interrelation among Solvable Potentials and Extensions of
SWKB Quantization Condition*, equation (3.8) in Section 3.1.1.
https://arxiv.org/abs/2507.22381

For each level n and positive oscillator parameter ω, the integral between
the two turning points equals nπ. The turning points coincide for n = 0.
-/

open scoped Interval

namespace OMA.S_arxiv_2507_22381

theorem main : ∀ (n : ℕ) (ω : ℝ), 0 < ω →
    let a := Real.sqrt (2 * (n : ℝ) / ω)
    (∫ z in (-a)..a, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2)) =
      (n : ℝ) * Real.pi := by
  sorry

end OMA.S_arxiv_2507_22381
