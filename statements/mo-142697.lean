import Mathlib

/-!
# Positiveness of the double integral
Source: https://mathoverflow.net/questions/142697

The question asks to prove that the double integral

  ∫_{-1}^{1} dτ τ ∫_0^∞ dk k sin(k r τ) / (1 + β k^α)^(2/(1-α))

is positive for all r > 0, β > 0 and 0 < α < 1, adding that for α ≤ 1/2 the inner
integral should be considered as a generalized function.

What is formalized: for all such r, β, α, the truncated double integral

  I(R) = ∫_{-1}^{1} τ (∫_0^R k sin(k r τ) / (1 + β k^α)^(2/(1-α)) dk) dτ

converges as R → ∞ to a limit L, and L > 0.

Formalization choices:
* The improper inner integral is read as the cutoff limit R → ∞, taken after the outer
  integral. For α > 1/2 the inner integrand is absolutely integrable on (0, ∞)
  (it decays like k^(1 - 2α/(1-α))), the inner integrals are bounded uniformly in τ and R,
  and dominated convergence shows that the limit of I(R) is exactly the ordinary double
  integral. For α ≤ 1/2 this cutoff is the standard way to give the generalized-function
  reading a value: pairing with the τ-weight first gives
  I(R) = ∫_0^R k h(k r) w(k) dk with h(u) = 2 (sin u - u cos u)/u^2 and
  w(k) = (1 + β k^α)^(-2/(1-α)), and this converges as R → ∞ for every α in (0,1)
  (the leading term is a cos(k r) times a decreasing power of k, Dirichlet test).
  So the statement is not vacuous by a junk value: the limit exists in all cases, and the
  claim is that it exists and is positive.
* The question's 'positive' is read as strictly positive.
* Powers with real exponents are Real.rpow; all bases are nonnegative here
  (k ≥ 0 and 1 + β k^α ≥ 1), so no junk values of rpow arise.
* Numerical sanity check (trapezoid rule on the swapped form, averaged over the last
  period): r = β = 1 gives about 0.50, 0.119, 0.0017 for α = 0.2, 0.5, 0.8; all tested
  parameter choices gave positive values.
-/

namespace OMA.S_mo_142697

open Filter Topology

theorem main :
    ∀ r β α : ℝ, 0 < r → 0 < β → 0 < α → α < 1 →
      ∃ L : ℝ, 0 < L ∧
        Tendsto
          (fun R : ℝ => ∫ τ in (-1 : ℝ)..1, τ *
            ∫ k in (0 : ℝ)..R, k * Real.sin (k * r * τ) / (1 + β * k ^ α) ^ (2 / (1 - α)))
          atTop (𝓝 L) := by
  sorry

end OMA.S_mo_142697
