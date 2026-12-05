import Mathlib

open scoped BigOperators

namespace OMA.S_mo_466051

/-- Riemann's kernel
`Φ(u) = ∑_{n ≥ 1} (2 π² n⁴ e^{9u} - 3 π n² e^{5u}) exp(-π n² e^{4u})`,
so that `Ξ(z) = 2 ∫_0^∞ Φ(u) cos(z u) du` is the Riemann Xi function
(here the summation index `n : ℕ` stands for `n + 1 ≥ 1`). -/
noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
      * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))

/-- The Lagarias–Montague function
`Ξ_λ^{-1}(z) = 2 ∫_0^∞ e^{λ u²} Φ(u) (sin(z u) / u) du`
(the antiderivative of the de Bruijn–Newman deformation `Ξ_λ` vanishing at `0`). -/
noncomputable def XiInv (lam : ℝ) (z : ℂ) : ℂ :=
  2 * ∫ u in Set.Ioi (0 : ℝ),
    ((Real.exp (lam * u ^ 2) * Phi u : ℝ) : ℂ) * (Complex.sin (z * u) / u)

/-- Lemma 3.2 of Lagarias–Montague: for every real `λ` the function `Ξ_λ^{-1}` is entire
and of order exactly `1`, i.e. `limsup_{r → ∞} log log M(r) / log r = 1` where
`M(r) = max_{|z| = r} |Ξ_λ^{-1}(z)|`. Equivalently: for each `ε > 0` one has
`|Ξ_λ^{-1}(z)| ≤ exp(|z|^{1+ε})` for all `z` of large modulus, while
`|Ξ_λ^{-1}(z)| > exp(|z|^{1-ε})` at points `z` of arbitrarily large modulus. -/
theorem main : ∀ lam : ℝ,
    Differentiable ℂ (XiInv lam) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      ‖XiInv lam z‖ ≤ Real.exp (‖z‖ ^ (1 + ε))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ z : ℂ, R ≤ ‖z‖ ∧
      Real.exp (‖z‖ ^ (1 - ε)) < ‖XiInv lam z‖) := by
  sorry

end OMA.S_mo_466051
