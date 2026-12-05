import Mathlib

/-!
# Equivalence of Sobolev norms for smooth functions with compact support

Source: https://mathoverflow.net/questions/480883
Credit: @Andyi955

Let n >= 1 and s > 0. For a smooth function f in C_c^infty((0, 1)^n) (so that its
1-periodic extension f_tilde to T^n = (R / Z)^n is also smooth), define the Fourier
transform on R^n and Fourier series coefficients on T^n by
  fourierHat f xi = integral_{R^n} exp(2 * pi * i * (x . xi)) * f(x) dx,
  fourierSeriesCoeff f tau = integral_{[0, 1]^n} exp(2 * pi * i * (tau . x)) * f(x) dx,
and the squared H^s Sobolev norms by
  ||f||_{H^s(R^n)}^2 = integral_{R^n} (1 + |xi|)^{2s} |fourierHat f xi|^2 dxi,
  ||f_tilde||_{H^s(T^n)}^2 = sum_{tau in Z^n} (1 + |tau|)^{2s} |fourierSeriesCoeff f tau|^2.
The question asks whether these two Sobolev norms are equivalent on C_c^infty((0, 1)^n)
for every n >= 1 and s > 0.
-/

namespace OMA.S_mo_480883

/-- The Fourier transform of `f : EuclideanSpace ℝ (Fin n) → ℂ` as defined in MO-480883:
`∫ x, exp (2 * π * i * (x · ξ)) * f x`. -/
noncomputable def fourierHat {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x, Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin n, x i * ξ i : ℝ)) * f x

/-- The Fourier series coefficient of the 1-periodic extension of `f` at `τ : Fin n → ℤ`:
`∫ x in [0, 1]^n, exp (2 * π * i * (τ · x)) * f x`. -/
noncomputable def fourierSeriesCoeff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (τ : Fin n → ℤ) : ℂ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1},
    Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin n, (τ i : ℝ) * x i : ℝ)) * f x

/-- The squared `H^s(ℝ^n)` Sobolev norm of `f`. -/
noncomputable def sobolevRnSq {n : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ ξ, (1 + ‖ξ‖) ^ (2 * s) * ‖fourierHat f ξ‖ ^ 2

/-- The squared `H^s(𝕋^n)` Sobolev norm of the 1-periodic extension of `f`. -/
noncomputable def sobolevTnSq {n : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∑' τ : Fin n → ℤ,
    (1 + ‖WithLp.toLp 2 (fun i : Fin n => (τ i : ℝ))‖) ^ (2 * s) *
      ‖fourierSeriesCoeff f τ‖ ^ 2

/-- Smooth functions compactly supported inside the open unit cube `(0, 1)^n`,
so that both `f` and its 1-periodic extension are smooth. -/
def IsSmoothCompactSupportUnitCube {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Are the `H^s(ℝ^n)` and `H^s(𝕋^n)` Sobolev norms equivalent on `C_c^∞((0, 1)^n)`
for every `n ≥ 1` and `s > 0`? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (s : ℝ), 0 < s →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, IsSmoothCompactSupportUnitCube f →
          c * sobolevTnSq s f ≤ sobolevRnSq s f ∧
          sobolevRnSq s f ≤ C * sobolevTnSq s f := by
  sorry

end OMA.S_mo_480883
