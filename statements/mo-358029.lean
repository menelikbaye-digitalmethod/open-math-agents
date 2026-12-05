import Mathlib

/-!
# Failure in numerical experiment of singular integral equation?

Source: https://mathoverflow.net/questions/358029
Credit: @pankajarm

What is stated: for the kernel G(t,s) = -(1/(2 pi)) (ln(4 sin^2((t-s)/2)) - 1) of the question,
(1) for every t the function s -> G(t,s) is integrable on [0, 2 pi] (the logarithmic singularity
on the diagonal is integrable, so the integrals below are genuine);
(2) the double integral of program 1, of G(t,s) e^{is} e^{it} over [0, 2 pi]^2, is exactly 0;
(3) the double integral of program 2, of G(t,s) e^{2is} e^{it} over [0, 2 pi]^2, is exactly 0.
So the value the asker expects for program 1 (namely 1) is wrong: both exact values are 0, the
outputs 6.9e-11 and 2.6e-9 of the split-domain programs are correct to rounding, and there is no
contradiction between numerics and theory. (The eigenfunction relation gives a nonzero value only
when e^{it} is replaced by its complex conjugate e^{-it}, which the programs do not do.)
Reading choices: the double integral over the square is written as the iterated integral, t
outer and s inner (the order is immaterial by Fubini, given (1)); the kernel is real valued and
cast to the complex numbers; on the diagonal t = s Lean's convention log 0 = 0 gives G a finite
value, which does not affect any integral.
Asks left out: why the first Matlab call returns NaN (evaluation of log 0 on the diagonal), the
value 2 pi / |n| of the correctly conjugated integrals, and the remarks on the Petrov-Galerkin
method.
How it is settled: proved in the proof file; by 2 pi-periodicity of the kernel the inner integral
equals a constant times e^{2it} (resp. e^{3it}), whose integral over a period vanishes;
integrability comes from Mathlib's theorem on logarithms of real-analytic functions.
-/

namespace OMA.S_mo_358029

/-- The kernel `G(t,s) = -(1/(2 pi)) (ln(4 sin^2((t-s)/2)) - 1)` of the question (the value on
the diagonal, where Lean's `Real.log 0 = 0` is used, plays no role in the integrals). -/
noncomputable def G (t s : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * (Real.log (4 * Real.sin ((t - s) / 2) ^ 2) - 1)

theorem main :
    (∀ t : ℝ, IntervalIntegrable (fun s : ℝ => G t s) MeasureTheory.volume 0 (2 * Real.pi)) ∧
    (∫ t in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..2 * Real.pi,
      (G t s : ℂ) * (Complex.exp (Complex.I * s) * Complex.exp (Complex.I * t))) = 0 ∧
    (∫ t in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..2 * Real.pi,
      (G t s : ℂ) * (Complex.exp (2 * Complex.I * s) * Complex.exp (Complex.I * t))) = 0 := by sorry

end OMA.S_mo_358029
