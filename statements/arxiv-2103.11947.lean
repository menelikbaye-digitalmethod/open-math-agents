import Mathlib

/-!
# Spectral density of the real Kac–Murdock–Szegő matrix

Safari Mukeru and Mmboniseni P. Mulaudzi, *Zeros of Gaussian power series,
Hardy spaces and determinantal point processes*, Section 6.2,
the displayed spectral density formula for real q.
https://arxiv.org/abs/2103.11947

The bilateral Fourier series of the Toeplitz sequence with coefficients
given by q raised to the absolute value of the index sums to the Poisson
kernel on the circle.
-/

namespace OMA.S_arxiv_2103_11947

noncomputable def spectralTerm (q θ : ℝ) (n : ℤ) : ℂ :=
  (q : ℂ) ^ n.natAbs * Complex.exp ((n : ℂ) * ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

theorem main : ∀ q θ : ℝ, |q| < 1 →
    (∑' n : ℤ, spectralTerm q θ n) =
      (1 - (q : ℂ) ^ 2) / (1 - 2 * q * (Real.cos (2 * Real.pi * θ) : ℂ) + (q : ℂ) ^ 2) := by
  sorry

end OMA.S_arxiv_2103_11947
