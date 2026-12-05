import Mathlib

/-!
# Positivity of the covariance matrix of fractional Brownian motion

Title of the post: 'proof that the covariance function for a fractional
Brownian motion / fractional Gaussian free field is well defined'.

Source: https://mathoverflow.net/questions/378078
Credit: @xor2k

The posing sentences, quoted from the post (TeX as posted):

'Given $0 < t_1 < \dots < t_n$, we can show that the matrix $\Omega$ whose
entries are defined by $M_{i,j} = min(t_i,t_j)$ is symmetric definite positive.'

'I would like to prove that the matrix whose entries are
$M_{i,j} = t_i^{2h}+t_j^{2h}-|t_i-t_j|^{2h}$ is also positive. This is the
covariance matrix of the fractional brownian motion, but I would like to prove
the positivity without relying on this fact.'

Reading choices.
* The points: an arbitrary number n of reals (n = 0 allowed, then the claim is
  empty) with 0 < t_1 < ... < t_n, as in the post; formalised as a strictly
  monotone t : Fin n → ℝ with positive values.
* The exponent: the post does not give the range of h. The matrix is said to be
  the covariance of fractional Brownian motion, so h is the Hurst parameter,
  0 < h < 1; the boundary value h = 1 (where M = 2 t tᵀ) is included here as
  well. For h > 1 the claim is false (h = 3/2, t = (1,2,3) has a negative
  eigenvalue), so the range cannot be extended upwards.
* 'positive': the word is read in both possible ways, and both are stated.
  (a) positive semidefinite (what is needed for a covariance function to be
  'well defined', and what the answer on the page proves), for 0 < h ≤ 1;
  (b) positive definite ('also' after 'symmetric definite positive'), for
  0 < h < 1. For h = 1 and n ≥ 2 the matrix has rank one, so (b) cannot hold
  there.
* Powers are real powers (Real.rpow) of nonnegative bases; positivity is
  Mathlib's Matrix.PosSemidef / Matrix.PosDef for real matrices (symmetric
  and xᵀ M x ≥ 0, respectively > 0 for x ≠ 0).
* The last sentence of the post ('Extra points if the proof applies for a
  (potentially fractional) Gaussian free field') is not a precise claim and is
  not formalised.

Disclosure: the answer 378123 on the page (not accepted) proves part (a) for
0 < h < 1 from the Mandelbrot - van Ness integral representation of the
covariance, citing Nourdin's book for that identity; the answer 452765 (not
accepted) sketches a Fourier proof. Neither discusses strict definiteness.
The offline copy of the page ends in April 2024; later answers were not
available.

Numerical check: 20000 random instances (n ≤ 7, h in (0.01,1)) all have a
positive smallest eigenvalue.
-/

namespace OMA.S_mo_378078

/-- The matrix of the post: M i j = t_i^(2h) + t_j^(2h) - |t_i - t_j|^(2h). -/
noncomputable def fbmMatrix {n : ℕ} (t : Fin n → ℝ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => t i ^ (2 * h) + t j ^ (2 * h) - |t i - t j| ^ (2 * h)

theorem main : ∀ (n : ℕ) (t : Fin n → ℝ) (h : ℝ), (∀ i, 0 < t i) → StrictMono t →
    0 < h → h ≤ 1 →
    (fbmMatrix t h).PosSemidef ∧ (h < 1 → (fbmMatrix t h).PosDef) := by
  sorry

end OMA.S_mo_378078
