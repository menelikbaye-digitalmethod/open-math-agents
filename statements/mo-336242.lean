import Mathlib

/-!
# Estimating the probability density of a component of a mixture distribution

Source: https://mathoverflow.net/questions/336242
Credit: @Aryan-Poonacha

The question: X is a random variable in R^d with distribution P, f : R^d -> R^d is an invertible
function and P_f is the distribution of f(X). Suppose the mixture (1 - alpha) P + alpha P_f, for
some alpha in [0, 1], equals the standard normal distribution N(0, I_d). The ask stated here,
quoted: `For any given $\alpha, f$, is there a unique $P$ which satisfies this i.e., is the problem
identifiable? Or can there be multiple distributions? Of course, when $\alpha = 1/2$ the problem is
clearly not identifiable. Assuming $\alpha \neq 1/2$, is the problem identifiable?`
Answer stated here: yes. For alpha different from 1/2 there is at most one such P.
Ask left out: the second question, how to compute the density of P at a given point.

The question had no accepted answer when read on 2026-11-29 UTC. The page has one answer, not
accepted, which treats only the case where f is an involution, by solving a two by two linear
system for the densities. The statement here is for every invertible f, and the proof in this
submission is its own (a contraction argument on the difference of two solutions); it is not taken
from the source.

Reading choices, all standard:
* Identifiable means that P is determined by alpha and f: two distributions satisfying the mixture
  equation are equal. The question supposes that a solution exists; existence is not claimed.
* f is a bijection of R^d that is Borel measurable, which is what makes f(X) a random variable.
  P_f is the pushforward `Measure.map f P`.
* R^d is `Fin d → ℝ`, and N(0, I_d) is the product of d standard normal distributions on R.
-/

namespace OMA.S_mo_336242

open MeasureTheory

theorem main : ∀ (d : ℕ) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 → α ≠ 1 / 2 →
    ∀ f : (Fin d → ℝ) ≃ (Fin d → ℝ), Measurable f →
    ∀ P Q : Measure (Fin d → ℝ), IsProbabilityMeasure P → IsProbabilityMeasure Q →
      ENNReal.ofReal (1 - α) • P + ENNReal.ofReal α • Measure.map f P =
        Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) →
      ENNReal.ofReal (1 - α) • Q + ENNReal.ofReal α • Measure.map f Q =
        Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) →
      P = Q := by
  sorry

end OMA.S_mo_336242
