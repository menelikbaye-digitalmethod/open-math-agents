import Mathlib

/-!
# Fourier transform of the interval exponential modes

Masatoshi Suzuki, *Weil’s quadratic form via the screw function*,
the Fourier-transform identity in the proof of Lemma 3.1.
https://arxiv.org/abs/2606.09096

The n-th exponential mode on the interval from −a to a has Fourier transform
2 sin(az + nπ) divided by z + nπ/a. At the removable singularity the
integrand is constant and the transform has value 2a.
-/

namespace OMA.S_arxiv_2606_09096

noncomputable def intervalMode (a : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi : ℂ) * n / a * x)

theorem main : ∀ (a : ℝ) (n : ℤ) (z : ℂ), 0 < a →
    (∫ x in -a..a, intervalMode a n x * Complex.exp (Complex.I * z * x)) =
      if z + (Real.pi : ℂ) * n / a = 0 then 2 * (a : ℂ)
      else 2 * Complex.sin ((a : ℂ) * z + n * (Real.pi : ℂ)) /
        (z + (Real.pi : ℂ) * n / a) := by
  sorry

end OMA.S_arxiv_2606_09096
