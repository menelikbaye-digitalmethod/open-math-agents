import Mathlib

/-!
# Inverting Carlson's iterative approximation to arctangent

Source: https://mathoverflow.net/questions/287506
Credit: @harryxo

Can the dyadically rescaled tangent approximation to arctangent be inverted to compute
tangent by iteration with an error given by a power series in the dyadic scale squared?

Formalization notes:
* Carlson's approximant in the question is
  $A_n(u)=2^n\tan(2^{-n}\arctan u)$. The statement asks for an iterative inverse of
  this approximant, the inversion question in the final paragraph.
* On the principal interval $(-\pi/2,\pi/2)$ for arctangent inversion, start at
  $x/2^n$ and apply the rational double-angle step $n$ times. Every denominator
  in this iteration is required to be positive.
* The inverse identity is exact at each $n$. The error is eventually $e_x(4^{-n})$,
  where $e_x$ is real analytic at zero and $e_x(0)=0$. Thus its coefficients depend
  on $x$ and are fixed across the extrapolation levels.
-/

namespace OMA.S_mo_287506

open Filter
open scoped Topology

/-- One step of tangent angle doubling. -/
noncomputable def doubleTangent (u : ℝ) : ℝ := 2 * u / (1 - u ^ 2)

/-- Invert the dyadic rescaling by doubling the angle repeatedly. -/
noncomputable def tangentApprox (n : ℕ) (x : ℝ) : ℝ :=
  doubleTangent^[n] (x / (2 : ℝ) ^ n)

theorem main : ∀ (x : ℝ), |x| < Real.pi / 2 →
    (∀ n j : ℕ, j < n → 0 < 1 - (doubleTangent^[j] (x / (2 : ℝ) ^ n)) ^ 2) ∧
    (∀ n : ℕ, (2 : ℝ) ^ n * Real.tan (Real.arctan (tangentApprox n x) / 2 ^ n) = x) ∧
    (∃ e : ℝ → ℝ, AnalyticAt ℝ e 0 ∧ e 0 = 0 ∧
      ∀ᶠ n : ℕ in atTop, Real.tan x = tangentApprox n x + e ((1 / 4 : ℝ) ^ n)) := by
  sorry

end OMA.S_mo_287506
