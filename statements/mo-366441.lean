import Mathlib

/-!
# If f : U_1 → L^p(μ; E_2) is Fréchet differentiable, can we say anything about the Fréchet differentiability of u ↦ f(u)(ω)?

Source: https://mathoverflow.net/questions/366441
Credit: @pankajarm

What is stated: the answer is no, by a counterexample. For every exponent p with 1 ≤ p < ∞ there
is a map f from the real line into L^p of Lebesgue measure on the interval [0,1) (so E_1 = E_2 = ℝ,
U_1 = ℝ, x = 0) which is Fréchet differentiable at 0 (with derivative 0), and such that for EVERY
choice of representatives g u of the classes f u, for almost every ω the real function
u ↦ g u ω is not differentiable at 0.
Reading choices: L is the Banach space L^p (Mathlib `Lp`); since its elements are classes, the
pointwise map u ↦ f(u)(ω) is made precise by quantifying over all families of representatives
g with g u = f u almost everywhere for each u, which also covers the semi-normed reading. The
measure space is ℝ with Lebesgue measure restricted to [0,1), a finite (so σ-finite) measure.
Differentiability at the single point x = 0 is what the question assumes. p = ∞ is excluded.
Asks left out: whether positive results hold on suitable closed subspaces (Sobolev spaces,
continuous representatives), which the asker only speculates about.
How it is settled: refuted by the explicit family f u = u times the indicator of the closed ball
of radius u around the fractional part of 1/u (a moving bump), in the proof file.
-/

namespace OMA.S_mo_366441

open MeasureTheory

theorem main : ∀ (p : ENNReal) [Fact (1 ≤ p)], p ≠ ⊤ →
    ∃ f : ℝ → Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1)),
      HasFDerivAt f (0 : ℝ →L[ℝ] Lp ℝ p (volume.restrict (Set.Ico (0 : ℝ) 1))) 0 ∧
      ∀ g : ℝ → ℝ → ℝ, (∀ u, g u =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] f u) →
        ∀ᵐ ω ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          ¬ DifferentiableAt ℝ (fun u => g u ω) 0 := by sorry

end OMA.S_mo_366441
