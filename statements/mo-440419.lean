import Mathlib

/-!
# Convergence of Green's function of fractional heat equation

Source: https://mathoverflow.net/questions/440419
Credit: @pankajarm

What is stated: for every dimension d and every time t > 0, the Green's function P(t,x;s) of the
fractional heat equation u_t + (-Δ)^s u = 0 on ℝ^d converges, as s → 1 from below, to the Green's
function of the heat equation, and the convergence is uniform in x: for every ε > 0, for all s < 1
close enough to 1, |P(t,x;s) - P(t,x;1)| < ε for all x at once. So the answer to the yes/no
question (the asker guessed no) is yes.
Reading choices: P(t,x;s) is the Fourier inversion integral of the symbol exp(-t |ξ|^(2s)), which
is what the asker's definition of (-Δ)^s as the Fourier multiplier by |ξ|^(2s) gives:
P(t,x;s) = (2π)^(-d) ∫ exp(i <x,ξ>) exp(-t |ξ|^(2s)) dξ (`P` below). The limit is the heat kernel
(4πt)^(-d/2) exp(-|x|^2/(4t)) (`heat` below); the asker writes exp(-|x|^2/(2t)), which does not
match the multiplier |ξ|^2 with the prefactor (4πt)^(-d/2), so the kernel of u_t = Δu is used.
Converges is read as convergence of the values for fixed t > 0; the uniform-in-x form proved here
is stronger than pointwise convergence. The filter `nhdsWithin 1 (Set.Iio 1)` is the limit s → 1
from below.
Asks left out: the asymptotics of the implied constants in the two-sided bound
t / (t^(1/s) + |x|^2)^((d+2s)/2), and the request for references.
How it is settled: proved, by dominated convergence on the Fourier side (the symbols are dominated
by exp(t - t|ξ|) for s ≥ 1/2) and the Gaussian Fourier integral, in the proof file.
-/

namespace OMA.S_mo_440419

/-- The Green's function of `u_t + (-Δ)^s u = 0` on `ℝ^d`, by Fourier inversion. -/
noncomputable def P (d : ℕ) (s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d *
    ∫ ξ : EuclideanSpace ℝ (Fin d),
      Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
        ((Real.exp (-t * ‖ξ‖ ^ (2 * s)) : ℝ) : ℂ)

/-- The heat kernel `(4πt)^(-d/2) exp(-|x|^2/(4t))` on `ℝ^d`. -/
noncomputable def heat (d : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

theorem main : ∀ (d : ℕ) (t : ℝ), 0 < t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), ∀ x : EuclideanSpace ℝ (Fin d),
      ‖P d s t x - ((heat d t x : ℝ) : ℂ)‖ < ε := by sorry

end OMA.S_mo_440419
