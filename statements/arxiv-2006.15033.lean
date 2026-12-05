import Mathlib

/-!
# The Fourier kernel of the Beltrami equation off the poles

Alberto Enciso, Daniel Peralta-Salas, and Álvaro Romaniega,
*Beltrami fields exhibit knots and chaos almost surely*, kernel calculation in the
proof of Proposition 2.1. https://arxiv.org/abs/2006.15033

On the unit sphere, the Fourier equation for a Beltrami field is i ξ × v = v.
Away from the two poles (±1, 0, 0), its complex solution space is exactly the
line spanned by the polynomial vector p from equation (2.4).
-/

namespace OMA.S_arxiv_2006_15033

noncomputable def normalization (x : ℝ) : ℂ :=
  (↑(Real.sqrt (15 / Real.pi) / 8) : ℂ) * (1 + ↑(Real.sqrt 7) * Complex.I * x)

noncomputable def polarization (x y z : ℝ) : Fin 3 → ℂ :=
  normalization x • ![(x : ℂ)^2 - 1, x * (y : ℂ) - Complex.I * z,
    x * (z : ℂ) + Complex.I * y]

theorem main : ∀ (x y z : ℝ), x^2 + y^2 + z^2 = 1 → x^2 ≠ 1 →
    ∀ v : Fin 3 → ℂ,
    (Complex.I • crossProduct ![(x : ℂ), (y : ℂ), (z : ℂ)] v = v) ↔
      ∃ c : ℂ, v = c • polarization x y z := by
  sorry

end OMA.S_arxiv_2006_15033
