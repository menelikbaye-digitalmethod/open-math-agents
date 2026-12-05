import Mathlib

/-!
# A finite formula for the integral of four Hermite polynomials with squared weight

Source: https://arxiv.org/abs/1911.03942, the question following (1.6) in
*Question about integral of product of four Hermite polynomials integrated
with squared weight*, by Alexander Minakov.

For the physicists' Hermite polynomials, the normalized integral is a finite
sum of the coefficients of their product against the centered Gaussian moments.
Only the even coefficients contribute, with weight `(2j-1)!! / 4^j` at degree
`2j`, using `(-1)!! = 1`.
-/

namespace OMA.S_arxiv_1911_03942

open Polynomial MeasureTheory

/-- The physicists' normalization is `Hₙ(x) = 2^(n/2) Heₙ(√2 x)`. -/
noncomputable def physicistsHermite (n : ℕ) : ℝ[X] :=
  C ((√(2 : ℝ)) ^ n) * ((hermite n).map (Int.castRingHom ℝ)).comp (C (√(2 : ℝ)) * X)

/-- The `d`th moment of the probability density `√(2/π) exp(-2x²)`. -/
noncomputable def gaussianMoment (d : ℕ) : ℝ :=
  if Even d then (↑(d - 1).doubleFactorial : ℝ) / 4 ^ (d / 2) else 0

theorem main : ∀ n m l k : ℕ,
    let p := physicistsHermite n * physicistsHermite m *
      physicistsHermite l * physicistsHermite k
    Real.sqrt (2 / Real.pi) * (∫ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2)) =
      ∑ d ∈ p.support, p.coeff d * gaussianMoment d := by
  sorry

end OMA.S_arxiv_1911_03942
