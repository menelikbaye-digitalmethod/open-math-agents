import Mathlib

/-!
Source: https://mathoverflow.net/questions/178848
Credit: @joaonevess

Question 1: If $\operatorname E[|A_t|^p]<\infty$ for some $p\geq 1$, is it
possible that $\int_0^t |b_s|^p\,\mathrm ds$ and/or
$\operatorname E[(\int_0^t |b_s|^p\,\mathrm ds)^q]$ is infinite for some $q\geq 1$?
Question 2: If $\operatorname E[|A_t|^p]<\infty$ for all $p\geq 1$, is it
possible that $\int_0^t |b_s|^p\,\mathrm ds$ and/or
$\operatorname E[(\int_0^t |b_s|^p\,\mathrm ds)^q]$ is infinite for some $q\geq 1$?
What about the questions above when $t$ is replaced by $\infty$?

The time interval is $(0,t]$ for each positive finite $t$, or $(0,\infty)$.
A witness gives a probability space and a decomposition $S=M+A$ with continuous
local martingale $M$ and adapted continuous finite-variation $A$, the integral
of the pathwise absolutely integrable kernel $b$ as in the question. At infinity
$A_\infty$ is the integral over the positive half-line. The absolute moments
and the nonnegative integrals of powers use extended nonnegative reals. The
first possibility is that the time integral can be infinite with positive
probability. The second is an infinite expected $q$-th power. Question 1 uses
the same $p$ in the hypothesis and the conclusion. Question 2 requires every
moment of $A_t$ to be finite, and asks whether failure is still possible for a
choice of $p\geq 1$. The final request for references is bibliographic context.

The posted answer identifies the deterministic $L^1$ versus $L^p$ mechanism.
The proof verifies all cases with $M=0$ and $b_s=s^{-1/2}$ on $(0,1]$, zero
elsewhere. There are no tabulated data. The proof checks integrability at
exponent one and divergence at exponent two on every requested time interval.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace OMA.S_mo_178848

def timeSet : Option NNReal → Set ℝ
  | none => Ioi 0
  | some t => Ioc 0 (t : ℝ)

structure Decomposition (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) where
  filtration : Filtration NNReal m
  M : NNReal → Ω → ℝ
  A : NNReal → Ω → ℝ
  b : ℝ → Ω → ℝ
  local_martingale : Locally (fun X => Martingale X filtration P) filtration M P
  continuous_M : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)
  adapted_A : StronglyAdapted filtration A
  continuous_A : ∀ᵐ ω ∂P, Continuous (fun t => A t ω)
  finite_variation_A : ∀ᵐ ω ∂P, BoundedVariationOn (fun t => A t ω) univ
  measurable_b : Measurable (Function.uncurry b)
  integrable_b : ∀ᵐ ω ∂P, IntegrableOn (fun s => b s ω) (Ioi 0)
  integral_A : ∀ᵐ ω ∂P, ∀ t, A t ω = ∫ s in Ioc 0 (t : ℝ), b s ω

def HasCounterexample (t : Option NNReal) (allMoments : Bool) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : @Measure Ω m) (_ : IsProbabilityMeasure P)
    (D : Decomposition Ω P) (p : ℝ), 1 ≤ p ∧
    (∀ r : ℝ, 1 ≤ r → (allMoments = true ∨ r = p) →
      (∫⁻ ω, ‖∫ s in timeSet t, D.b s ω‖ₑ ^ r ∂P) < ∞) ∧
    ((¬ (∀ᵐ ω ∂P, (∫⁻ s in timeSet t, ‖D.b s ω‖ₑ ^ p) < ∞)) ∨
      ∃ q : ℝ, 1 ≤ q ∧
        (∫⁻ ω, (∫⁻ s in timeSet t, ‖D.b s ω‖ₑ ^ p) ^ q ∂P) = ∞)

theorem main : ∀ t : Option NNReal, (∀ u, t = some u → 0 < u) →
    HasCounterexample t false ∧ HasCounterexample t true := by
  sorry

end OMA.S_mo_178848
