import Mathlib

/-!
# Each component of the cubic map is harmonic

The question defines a map `f : ℝ³ → ℝ³` whose three components are all of the form
`a₁ xyz + a₂(-x³+3xy²) + a₃(3x²y-y³) + a₄(3y²z-z³) + a₅(-y³+3yz²) + a₆(3x²z-z³) + a₇(-x³+3xz²)`
(with coefficients `a_i`, resp. `b_i`, `c_i`) and observes that `Δf = 0`. This file formalizes
that observation: for arbitrary real coefficients `a₁, ..., a₇`, the Laplacian
`∂²/∂x² + ∂²/∂y² + ∂²/∂z²` of this polynomial in `ℝ[x, y, z]` is zero (so each of the three
components is harmonic). The conjecture that `f` cannot be injective is not formalized.

Source: https://mathoverflow.net/questions/437374

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_437374

theorem main : ∀ a : Fin 7 → ℝ,
    let x : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
    let p : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C (a 0) * (x * y * z) + MvPolynomial.C (a 1) * (-x ^ 3 + 3 * x * y ^ 2) +
      MvPolynomial.C (a 2) * (3 * x ^ 2 * y - y ^ 3) + MvPolynomial.C (a 3) * (3 * y ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 4) * (-y ^ 3 + 3 * y * z ^ 2) + MvPolynomial.C (a 5) * (3 * x ^ 2 * z - z ^ 3) +
      MvPolynomial.C (a 6) * (-x ^ 3 + 3 * x * z ^ 2)
    ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := by
  sorry

end OMA.S_mo_437374
