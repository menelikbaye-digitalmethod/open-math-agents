import Mathlib

/-! Source: https://mathoverflow.net/questions/351929/lp-convergence-of-truncated-legendre-series-approximation-to-inverse-error-fu
The source proposes the rate `n^(-0.08-2/p)` for the Legendre expansion of the
inverse error function. The theorem refutes that proposed family of bounds.
Here `x ∈ (0,1)` corresponds to `2*x-1` in the source domain. This affine change
preserves polynomial degree and rescales each finite Lᵖ norm by a fixed factor.
-/

open Polynomial Finset MeasureTheory
open scoped Interval

namespace OMA.S_mo_351929

noncomputable def gaussianCDF (y : ℝ) : ℝ :=
  1/2+(∫ x in (0:ℝ)..y, Real.exp (-x^2))/Real.sqrt Real.pi

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

/-- The inverse error function with its argument affinely normalized. -/
noncomputable def quantile : ℝ → ℝ := Function.invFun gaussianCDF

/-- The shifted Legendre polynomial, possibly differing from `P_i(2*x-1)` by a
sign. The sign cancels between the coefficient and the basis polynomial. -/
noncomputable def basis (i : ℕ) : ℝ[X] :=
  (shiftedLegendre i).map (Int.castRingHom ℝ)

/-- The orthogonal projection onto degrees at most `n` for the unit interval. -/
noncomputable def partialSum (n : ℕ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (((2:ℝ)*i+1) *
    ∫ x, quantile x * (basis i).eval x ∂unitMeasure) * basis i

theorem main : ¬ ∀ p : ℝ, 2 ≤ p → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n : ℕ, N ≤ n → 0 < n →
      MemLp ((partialSum n).eval-quantile) (ENNReal.ofReal p) unitMeasure ∧
      lpNorm ((partialSum n).eval-quantile) (ENNReal.ofReal p) unitMeasure ≤
        C*(n:ℝ)^(-(2:ℝ)/25-2/p) := by sorry

end OMA.S_mo_351929
