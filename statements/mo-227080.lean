import Mathlib

/-!
# Hilbert-metric expansion in the Pavon–Ferrante iteration

Source: https://mathoverflow.net/questions/227080/on-contractive-properties-of-a-nonlinear-matrix-algorithm
Credit: @parton69

We use the source's case with constant prior one, the nilpotent state
matrix with entry `A 1 0 = 1` and zero elsewhere, and `B = (1, 0)`.
The transfer vector on the unit circle is `(z⁻¹, z⁻²)`. This realization
is controllable and Schur stable.

A real symmetric trace-one matrix is written as
`((1+d, t), (t, 1-d))/2`. It is positive definite exactly when
`1 - d² - t² > 0`. The spectral denominator is `1 + t * z.re`.
The two real entries of the circular average kernel are the average
of its reciprocal and the average of `z.re` times its reciprocal.
The latter is `(1 - average)/t` for `t ≠ 0`, and zero at `t = 0`.
The imaginary off-diagonal average vanishes by reflection.

The displayed coordinate update is conjugation of this kernel by the
positive square root of the input matrix. For such a trace-one matrix
`X`, write `q = sqrt(1 - d² - t²)`; its positive square root is
`(X + (q/2) • 1) / sqrt (1+q)`. This gives the two coordinates below.

For two positive definite inputs, `distIndicator` is the square of
`cosh(d_H/2)` for the Hilbert metric in the question. This follows by
writing the normalized trace of the relative 2-by-2 matrix in terms
of its two positive eigenvalues. The indicator is strictly increasing
in the Hilbert distance. The ratio of determinants is unchanged for the
witnesses. Since the Thompson distance for two positive eigenvalues is
half the Hilbert distance plus half the absolute log determinant ratio,
both distances increase. The diagonal matrices are fixed by the update.
-/

namespace OMA.S_mo_227080

abbrev State := ℝ × ℝ

def determinantFactor (x : State) : ℝ := 1 - x.1 ^ 2 - x.2 ^ 2

noncomputable def kernelAverage (t : ℝ) : ℝ :=
  Real.circleAverage (fun z : ℂ => (1 + t*z.re)⁻¹) 0 1

noncomputable def step (x : State) : State :=
  let q := Real.sqrt (determinantFactor x)
  let a := kernelAverage x.2
  let b := (1-a)/x.2
  (x.1*(a+b*x.2/(1+q)), a*x.2+b*(q+x.2^2/(1+q)))

noncomputable def distIndicator (x y : State) : ℝ :=
  (1 - x.1*y.1 - x.2*y.2)^2 / (determinantFactor x * determinantFactor y)

theorem main : (∀ d : ℝ, step (d, 0) = (d, 0)) ∧ ∃ x y : State,
    0 < determinantFactor x ∧ 0 < determinantFactor y ∧
    0 < determinantFactor (step x) ∧ 0 < determinantFactor (step y) ∧
    determinantFactor (step x) * determinantFactor y =
      determinantFactor x * determinantFactor (step y) ∧
    distIndicator x y < distIndicator (step x) (step y) := by
  sorry

end OMA.S_mo_227080
