import Mathlib

/-!
# Fourier transform of a Euclidean Gaussian

Massimiliano Gubinelli and Vishnu Sanjay,
*On the weak coupling limit of the periodic quantum Lorentz gas*, Lemma C.1.
https://arxiv.org/abs/2601.07453

The Gaussian with parameter a > 0 on Euclidean d-space has a Gaussian
Fourier transform with reciprocal parameter and prefactor a^(-d/2).
-/

open scoped FourierTransform

namespace OMA.S_arxiv_2601_07453

theorem main :
    ∀ (d : ℕ) (a : ℝ) (ha : 0 < a) (ξ : EuclideanSpace ℝ (Fin d)),
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(a : ℂ) * (Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) ξ =
      (1 / (a : ℂ) ^ ((d : ℂ) / 2)) *
        Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 / (a : ℂ)) := by
  sorry

end OMA.S_arxiv_2601_07453
