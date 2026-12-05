import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Evaluating the unweighted square of a Bessel combination

Source: https://mathoverflow.net/questions/116682
Credit: @gjervis-max

The source suppresses the common Bessel order and gives positive radii for an
annular interval. For that domain and positive wavenumber, the proposed answer
is the convergent midpoint series for the integral with respect to `dr`.
The coefficients `A` and `B` are those in the question. The determinant in
their denominator must be nonzero.
-/

namespace OMA.S_mo_116682

open Filter Set
open scoped BigOperators Topology

/-- The first-kind Bessel function for positive `x` (DLMF 10.2.2).
Lean's reciprocal Gamma is zero at its poles, as the series requires. -/
noncomputable def besselJ (ν x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m * (x / 2) ^ (2 * (m : ℝ) + ν) /
    ((m.factorial : ℝ) * Real.Gamma ((m : ℝ) + ν + 1))

/-- The second-kind Bessel function for positive `x` (DLMF 10.2.3–4).
The punctured limit implements the removable singularity at integer orders. -/
noncomputable def besselY (ν x : ℝ) : ℝ :=
  limUnder (𝓝[≠] ν) fun μ : ℝ =>
    (Real.cos (Real.pi * μ) * besselJ μ x - besselJ (-μ) x) /
      Real.sin (Real.pi * μ)

/-- At index `n`, the state holds `(u_{n+1}, u_n, u_{n-1}, u_{n-2})`.
Here `u` is the Taylor series in `z = r / c - 1`, with midpoint `c` and
`κ = k * c`. Coefficients at negative indices are zero. -/
noncomputable def taylorState (ν κ u₀ u₁ : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (u₁, u₀, 0, 0)
  | n + 1 =>
    let (next, current, previous, earlier) := taylorState ν κ u₀ u₁ n
    let m : ℝ := n
    let new := -((m + 1) * (2 * m + 1) * next +
      (m ^ 2 + κ ^ 2 - ν ^ 2) * current + 2 * κ ^ 2 * previous + κ ^ 2 * earlier) /
      ((m + 2) * (m + 1))
    (new, next, current, previous)

noncomputable def taylorCoeff (ν κ u₀ u₁ : ℝ) (n : ℕ) : ℝ :=
  (taylorState ν κ u₀ u₁ n).2.1

/-- Squaring the midpoint series and integrating over a symmetric interval
leaves only even coefficients of the square. -/
noncomputable def integralTerm (ν κ u₀ u₁ c q : ℝ) (n : ℕ) : ℝ :=
  2 * c * q ^ (2 * n + 1) / (2 * (n : ℝ) + 1) *
    ∑ j ∈ Finset.range (2 * n + 1),
      taylorCoeff ν κ u₀ u₁ j * taylorCoeff ν κ u₀ u₁ (2 * n - j)

theorem main :
    ∀ (ν a b k V : ℝ), 0 < a → a < b → 0 < k →
      let J := besselJ ν
      let Y := besselY ν
      let D := deriv J (k * a) * deriv Y (k * b) - deriv J (k * b) * deriv Y (k * a)
      D ≠ 0 →
      let A := -deriv Y (k * a) * V / D
      let B := deriv J (k * a) * V / D
      let c := (a + b) / 2
      let q := (b - a) / (b + a)
      let κ := k * c
      let u₀ := A * J κ + B * Y κ
      let u₁ := κ * (A * deriv J κ + B * deriv Y κ)
      HasSum (integralTerm ν κ u₀ u₁ c q)
        (∫ r in a..b, (A * J (k * r) + B * Y (k * r)) ^ 2) := by
  sorry

end OMA.S_mo_116682
