import Mathlib

/-!
# Approximating an uncentered Gaussian rank-one matrix

Source: https://mathoverflow.net/questions/409440

Only the squared lengths q of the Gaussian row vectors enter the matrix. Their
joint law is the product of Gamma(d/2, rate d/2) laws (normalized chi-squares).
Approximate the one-dimensional Gaussian density by expanding the change of
precision to second order. This uses three fixed Gaussian moments of f and
simple functions of q. The probability of an operator-norm error exceeding any
fixed positive tolerance is O(N²/d³), which tends to zero when N and d are
comparable. The zeroth moment of f can have any value.
-/

namespace OMA.S_mo_409440

open MeasureTheory ProbabilityTheory

noncomputable def factor (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * q))⁻¹ * ∫ x : ℝ, f x * Real.exp (-(x^2) / (2*q))

noncomputable def moment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, (f x * Real.exp (-(x^2)/2)) * x^(2*k)

noncomputable def approx (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  let h := (1-q⁻¹)/2
  (Real.sqrt (2 * Real.pi * q))⁻¹ *
    (moment f 0 + h * moment f 1 + h^2/2 * moment f 2)

noncomputable def outer {N : ℕ} (a : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 a
  InnerProductSpace.rankOne ℝ v v

theorem main : ∀ (f : ℝ → ℝ), Measurable f → ∀ c : ℝ, c < 1 →
    (∀ x, |f x| ≤ Real.exp (c*x^2/2)) → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ d N : ℕ, 2 ≤ d → 1 ≤ N →
      (Measure.pi fun _ : Fin N => gammaMeasure ((d:ℝ)/2) ((d:ℝ)/2))
          {q | ε ≤ ‖outer (fun i => factor f (q i)) - outer (fun i => approx f (q i))‖}
        ≤ ENNReal.ofReal (C * (N:ℝ)^2 / (d:ℝ)^3) := by
  sorry

end OMA.S_mo_409440
