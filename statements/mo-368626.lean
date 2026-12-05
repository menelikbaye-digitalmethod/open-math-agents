import Mathlib

/-!
# Best bound of the complex Hilbert transform
Source: https://mathoverflow.net/questions/368626

The question recalls the sharp Pichorides bound for the Hilbert transform H on
real-valued functions, ‖H f‖_p ≤ A_p ‖f‖_p with A_p = tan (π / (2 p)) for
1 < p < 2, and asks whether the same bound also holds for complex-valued f. The
real-valued bound and its sharpness are taken as known in the question; what is
asked is the passage from real-valued to complex-valued functions.

The answer is yes, by the general principle pointed to on the question page
(Grafakos, Classical Fourier Analysis, Theorem 5.5.1): a linear operator on L^p
that maps real-valued functions to real-valued functions has the same best
constant on complex-valued functions as on real-valued ones. This file states
that principle for every such operator, not only for H:

for σ-finite measures μ, ν, an exponent 1 ≤ p < ∞, a ℂ-linear map
T : L^p(μ; ℂ) → L^p(ν; ℂ) sending a.e. real-valued functions to a.e. real-valued
functions, and any real A, the bound ‖T u‖_p ≤ A ‖u‖_p holds for all a.e.
real-valued u if and only if ‖T f‖_p ≤ A ‖f‖_p holds for all f.

So the admissible constants, hence the best one, are the same in both settings.
The Hilbert transform on L^p(ℝ), 1 < p < ∞, is ℂ-linear and maps real-valued
functions to real-valued functions, so taking X = Y = ℝ with Lebesgue measure,
T = H and A = tan (π / (2 p)) turns the real-valued Pichorides bound into the
complex-valued one, and no smaller constant works. The Hilbert transform and
the Pichorides bound themselves are not formalized here.
-/
namespace OMA.S_mo_368626

open MeasureTheory

theorem main :
    ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
      (p : ENNReal) [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ (T : Lp ℂ p μ →ₗ[ℂ] Lp ℂ p ν) (A : ℝ),
        (∀ u : Lp ℂ p μ, (∀ᵐ x ∂μ, (u x).im = 0) → ∀ᵐ y ∂ν, (T u y).im = 0) →
        ((∀ u : Lp ℂ p μ, (∀ᵐ x ∂μ, (u x).im = 0) → ‖T u‖ ≤ A * ‖u‖) ↔
          ∀ f : Lp ℂ p μ, ‖T f‖ ≤ A * ‖f‖) := by
  sorry

end OMA.S_mo_368626
