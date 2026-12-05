import Mathlib

namespace OMA.S_mo_393417

/-- `f(x) = Σ_n f_n e^{inx}` for a coefficient sequence `a = (f_n)_{n ∈ ℤ}`. -/
noncomputable def series (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/-- The fractional Laplacian via Fourier series:
`(-Δ)^s f(x) = Σ_n |n|^{2s} f_n e^{inx}`. -/
noncomputable def fracLap (s : ℝ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, ((|(n : ℝ)| ^ (2 * s) : ℝ) : ℂ) * a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

/--
MathOverflow 393417, "Property about the fractional Laplacian"
(https://mathoverflow.net/questions/393417).

For `0 < s < 1` and `f : [-π, π] → ℂ`, `f(x) = Σ_{n ∈ ℤ} f_n e^{inx}`, the fractional Laplacian is
`(-Δ)^s f(x) = Σ_{n ∈ ℤ} |n|^{2s} f_n e^{inx}`. The asker asks: is it true that, pointwise,
`\overline{f(x)} (-Δ)^s f(x) = |(-Δ)^{s/2} f(x)|^2`?  (1)

Translation choices: `f` is given by its coefficient sequence `a : ℤ → ℂ`; we require
`Σ_n (1 + |n|^{2s}) |f_n| < ∞`, so that all three series converge absolutely; the identity is
claimed for every `x ∈ [-π, π]`.
-/
theorem main :
    ∀ (s : ℝ), 0 < s → s < 1 → ∀ (a : ℤ → ℂ),
      Summable (fun n : ℤ => (1 + |(n : ℝ)| ^ (2 * s)) * ‖a n‖) →
      ∀ x : ℝ, x ∈ Set.Icc (-Real.pi) Real.pi →
        (starRingEnd ℂ) (series a x) * fracLap s a x = ((‖fracLap (s / 2) a x‖ ^ 2 : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_393417
