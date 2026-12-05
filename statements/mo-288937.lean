import Mathlib

/-!
# Functional equation involving integrals and exponential

Source: https://mathoverflow.net/questions/288937
Credit: @Aryan-Poonacha

The ask, quoted:

  Can we find on $\mathbb{R}^+$ a real positive function $f(x)$ (in $C^{\infty}$) such that:
  $$\int_0^{\infty} f(x) e^{\lambda \int_1^{x} f(t)^2 dt} dx=0$$
  where $\lambda$ is a complex number (with $0<\Re(\lambda)< \frac{1}{2}$) and where we impose
  following conditions on $f(x)$ near zero and infinity:
  $$f(x)\sim x^{-\frac{1}{2}} \; \; \; ( x\to 0) $$
  $$f(x)\sim x^{-\frac{1}{2} +a} \; \; \; ( x\to \infty) $$
  (with $a>0$)

Answer stated here: no. A comment on the question asks whether the integral is to vanish
identically in λ or whether f may depend on λ, and the asker replies that f does not depend on λ.
So the claim is: there are a function f and a real a > 0 such that the integral vanishes for every
complex λ with 0 < Re λ < 1/2. The statement below is the negation of that claim.

Left out: the closing sentence, which asks for ideas on how to handle the problem.

Conventions.
* f is a real function, positive at every x > 0 and smooth on the open half line
  (`ContDiffOn` of every finite order). Its values at x <= 0 play no role.
* The relation ~ is asymptotic equivalence: the quotient of the two sides tends to 1, as x tends
  to 0 from the right and as x tends to infinity. Powers are real powers (`Real.rpow`).
* The integral over (0, ∞) is read in the weakest usual sense, as an improper integral split at
  the point 1: the integrals from ε to 1 tend to some z as ε tends to 0 from the right, the
  integrals from 1 to R tend to -z as R tends to infinity, so that the total is 0. If the
  integrand is Lebesgue integrable on (0, ∞) with integral 0, these two limits exist, so the
  statement also rules out that reading.

The question had no accepted answer and no posted answer when read (2026-11-29 UTC). Its comments
contain no proof; one of them expects that many solutions exist. The answer and the proof here
are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_288937

open Filter Topology

theorem main :
    ¬ ∃ (f : ℝ → ℝ) (a : ℝ),
      0 < a ∧
      (∀ x : ℝ, 0 < x → 0 < f x) ∧
      (∀ n : ℕ, ContDiffOn ℝ n f (Set.Ioi 0)) ∧
      Tendsto (fun x : ℝ => f x / x ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun x : ℝ => f x / x ^ (-(1 / 2 : ℝ) + a)) atTop (𝓝 1) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → ∃ z : ℂ,
        Tendsto (fun ε : ℝ => ∫ x in ε..(1 : ℝ),
          (f x : ℂ) * Complex.exp (s * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)))
          (𝓝[>] 0) (𝓝 z) ∧
        Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R,
          (f x : ℂ) * Complex.exp (s * ((∫ t in (1 : ℝ)..x, f t ^ 2 : ℝ) : ℂ)))
          atTop (𝓝 (-z)) := by
  sorry

end OMA.S_mo_288937
