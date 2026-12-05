import Mathlib

/-!
# Eigenvalues of the interval Dirichlet-to-Neumann matrix

Sabine Bögli, James B. Kennedy, and Robin Lang,
*On the eigenvalues of the Robin Laplacian with a complex parameter*,
Section 2, equations (2.5) and (2.6).
https://arxiv.org/abs/1908.06041

For the interval of endpoints −a and a, the spectrum of the matrix in (2.5)
consists of the two values in (2.6) away from the trigonometric poles.
The parameter k denotes the chosen square root of the spectral parameter.
-/

namespace OMA.S_arxiv_1908_06041

open scoped Matrix

noncomputable def intervalDtN (a : ℝ) (k : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z := 2 * (a : ℂ) * k
  !![k * (-Complex.cot z), k * (Complex.sin z)⁻¹;
     k * (Complex.sin z)⁻¹, k * (-Complex.cot z)]

theorem main : ∀ (a : ℝ) (_ha : 0 < a) (k : ℂ)
    (_h : Complex.sin (2 * (a : ℂ) * k) ≠ 0) (α : ℂ),
    α ∈ spectrum ℂ (intervalDtN a k) ↔
    α = k * ((Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k)) ∨
    α = k * (-(Complex.sin (2 * (a : ℂ) * k))⁻¹ - Complex.cot (2 * (a : ℂ) * k)) := by
  sorry

end OMA.S_arxiv_1908_06041
