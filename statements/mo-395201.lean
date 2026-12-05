import Mathlib

/-!
# Inverse Laplace transform through contour integration
Source: https://mathoverflow.net/questions/395201

The post asks how to prove formally that F(s) = sin(s) / √s does not have an
inverse Laplace transform. There is no posted answer; the comments only note
that a computer algebra system returns a formula which a numerical check shows
to be wrong.

This file states the non-existence: there are no function f : (0, ∞) → ℂ and
abscissa σ₀ ∈ ℝ such that, for every s with Re s > σ₀, the Laplace integral
∫_0^∞ e^{-s t} f(t) dt converges absolutely and equals sin(s) / √s.

Modelling points.
* Having a Laplace transform is taken in the standard sense for functions:
  absolute convergence of the Laplace integral on an open right half-plane
  Re s > σ₀, with σ₀ arbitrary. Conditionally convergent Laplace integrals and
  distributions are not covered.
* √s is the principal branch, `s ^ (1 / 2 : ℂ)`. Only |√s|² = |s| matters for
  the result, so the branch plays no role.
* The post also says the argument should go through the Bromwich contour and
  asks how to represent the poles. That is a request about the method of proof
  and is not part of the statement. (F has no poles; the obstruction is that F
  is unbounded on every vertical line, while an absolutely convergent Laplace
  transform is bounded on closed right half-planes.)
-/
namespace OMA.S_mo_395201

open MeasureTheory

theorem main :
    ¬ ∃ (f : ℝ → ℂ) (σ₀ : ℝ), ∀ s : ℂ, σ₀ < s.re →
      IntegrableOn (fun t : ℝ => Complex.exp (-(s * t)) * f t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s * t)) * f t
        = Complex.sin s / s ^ (1 / 2 : ℂ) := by
  sorry

end OMA.S_mo_395201
