import Mathlib

/-!
# Positivity of the Fourier transform Re(conj(u_hat(xi)) * (F o u)_hat(xi)) >= 0

Source: https://mathoverflow.net/questions/455023
Credit: @thechendev-tech

Let F : [0, infty) -> [0, infty) be increasing, C^1, and L-Lipschitz with F(0) = 0.
Let u in L^1(R^d) with u >= 0 (so F o u in L^1(R^d)).
The question asks to prove or disprove whether
  Re(conj(u_hat(xi)) * (F o u)_hat(xi)) >= 0
for all xi in R^d, where u_hat(xi) = integral_{R^d} u(x) * exp(-i * <x, xi>) dx.
-/

namespace OMA.S_mo_455023

/-- Standard Fourier transform of a real-valued function on R^d:
    u_hat(xi) = integral_{R^d} u(x) * exp(-i * <x, xi>) dx. -/
noncomputable def fourierHat {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    (u x : ℂ) * Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))

theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (F : ℝ → ℝ) (L : NNReal),
      F 0 = 0 →
      (∀ y ≥ 0, 0 ≤ F y) →
      MonotoneOn F (Set.Ici 0) →
      ContDiffOn ℝ 1 F (Set.Ici 0) →
      LipschitzOnWith L F (Set.Ici 0) →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x, 0 ≤ u x) →
        MeasureTheory.Integrable u →
        MeasureTheory.Integrable (F ∘ u) →
        ∀ ξ : EuclideanSpace ℝ (Fin d),
          0 ≤ (starRingEnd ℂ (fourierHat u ξ) * fourierHat (F ∘ u) ξ).re := by
  sorry

end OMA.S_mo_455023
