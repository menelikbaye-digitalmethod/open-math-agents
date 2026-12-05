import Mathlib

/-!
# Convergence at the radius of convergence

Source: https://mathoverflow.net/questions/130629
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post considers, roughly speaking, a multivalued meromorphic function f that is single-valued
and holomorphic on the open unit disc and whose singularities on the unit circle are branch
points of finite order with no poles. It asks whether the Taylor series of f at 0 always
converges uniformly to f on the closed unit disc.

What main states. f : ℂ → ℂ is complex differentiable on the open unit disc; its values off
that disc play no role. The hypothesis on the unit circle is local: every point u with
‖u‖ = 1 is either a regular point of f or an algebraic branch point of finite order without a
pole on the sheet reached from the disc. This is stated as follows. There are a natural number
n ≥ 1, a real ρ > 0 and a function H complex differentiable on the disc ‖t‖ < ρ such that
f z = H ((1 - conj u * z) ^ (1 / n)) for every z in the open unit disc with ‖z - u‖ < ρ ^ n.
Powers are Mathlib's principal complex powers (Complex.cpow). For such z the base
1 - conj u * z has positive real part, so the root is the principal one. The case n = 1 is a
regular point. For n ≥ 2 this is the standard local (Puiseux) form of a multivalued
meromorphic function at a branch point of order n whose expansion has no negative powers.
Singular points are not assumed to be finitely many.

The conclusion uses the Taylor coefficients a m = (m!)⁻¹ * iteratedDeriv m f 0, indexed by
m : ℕ starting at 0. It asserts that there is a function F that is continuous on the closed
unit disc and equal to f on the open disc, such that the series of the norms of the a m
converges (Summable), and that the partial sums of a m * z ^ m over m < N converge to F
uniformly on the closed unit disc as N → ∞. Summability of the norms is a strengthening of the
question; the uniform convergence of the Taylor series to the continuous extension of f is the
question itself.

Not formalized. The global hypothesis that f continues to a multivalued meromorphic function
on the whole plane is not stated: only the local behaviour on the unit circle above enters.
Every function as in the post satisfies the hypothesis of main, so main implies the question
as asked.
-/

namespace OMA.S_mo_130629

theorem main :
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) →
      (∀ u : ℂ, ‖u‖ = 1 → ∃ (n : ℕ) (ρ : ℝ) (H : ℂ → ℂ), 0 < n ∧ 0 < ρ ∧
        DifferentiableOn ℂ H (Metric.ball 0 ρ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z - u‖ < ρ ^ n →
          f z = H ((1 - starRingEnd ℂ u * z) ^ ((1 : ℂ) / n))) →
      ∃ F : ℂ → ℂ, ContinuousOn F (Metric.closedBall 0 1) ∧ Set.EqOn F f (Metric.ball 0 1) ∧
        Summable (fun m : ℕ => ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0‖) ∧
        TendstoUniformlyOn
          (fun N z => ∑ m ∈ Finset.range N, (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 * z ^ m)
          F Filter.atTop (Metric.closedBall 0 1) := by
  sorry

end OMA.S_mo_130629
