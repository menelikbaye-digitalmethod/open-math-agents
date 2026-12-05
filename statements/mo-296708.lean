import Mathlib

/-!
# Certified Fourier quadrature for the Mangoldt exponential sum
Source: https://mathoverflow.net/questions/296708

Use the average of the absolute values on an equally spaced grid.
All grid evaluations are one discrete Fourier transform of the
coefficients collected by residue class, so an FFT can replace
separate evaluations. The displayed bound controls the deterministic
quadrature error without evaluating the exponential at random points.
-/

namespace OMA.S_mo_296708

open ArithmeticFunction

noncomputable def expSum (X : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), (↑(vonMangoldt n) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * n * t : ℝ) : ℂ))

noncomputable def slopeBound (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (X + 1), |vonMangoldt n| * (2 * Real.pi * n)

noncomputable def coefficients (X N : ℕ) (a : ZMod N) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), if (n : ZMod N) = a then (↑(vonMangoldt n) : ℂ) else 0

theorem main : ∀ (X N : ℕ) [NeZero N],
    (∀ j : ℕ, ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N)) ∧
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
       (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  sorry

end OMA.S_mo_296708
