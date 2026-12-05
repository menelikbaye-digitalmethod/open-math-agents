import Mathlib

/-!
# A sequence of compact operators, weak convergence versus strong convergence

Source: https://mathoverflow.net/questions/384392 (sharpe, 19 February 2021)
Credit: @sobrien032

> Question. If $u \in L^2(X,\mu)$ is bounded  and $\sup_{n \in \mathbb{N}}|S_nu|$ is
> a bounded function, can we show that
>
> \begin{align*} \lim_{n \to \infty}\int_{X}|T_nS_n u-TSu|^2\,d\mu=0 \,?
> \end{align*}

`main` states the affirmative answer.

Conventions:
* The measure space is arbitrary with finite total measure. Mathlib's `Lp` at
  exponent 2 is the space of almost-everywhere classes. The scalar field is
  real or complex, expressed using `RCLike` since the question leaves the field
  implicit. `L2Operator` abbreviates its bounded linear endomorphisms.
* Strong operator convergence means norm convergence on every vector. Weak
  operator convergence means convergence of every inner-product coefficient.
  Natural indices start at zero and relabel the source's positive integers.
* The nonnegative finite-valued kernels are jointly measurable. Their essential
  suprema use the product measure and take values in the extended nonnegative
  reals. A single positive finite `C` strictly bounds each essential supremum.
  The integral formula holds for each index and each input, almost everywhere
  in the output variable. Kernel values act as real scalars.
* Boundedness of `u` and uniform boundedness of the orbit are essential
  boundedness. The orbit bound holds on one conull set for every index, which
  is equivalent to the boundedness of the countable pointwise supremum for
  suitable representatives. The conclusion uses the displayed squared-error
  integral on representatives.
* The introductory observations and the addendum about a possible compactness
  approach give context for the quoted convergence question, the sole requested
  conclusion.
-/

namespace OMA.S_mo_384392

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Bounded linear endomorphisms of the scalar-valued L² space. -/
abbrev L2Operator (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) :=
  Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ

/-- The question's proposed limit under the uniform kernel and orbit bounds. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type*) [MeasurableSpace X]
      (μ : Measure X) [IsFiniteMeasure μ]
      (Tₙ Sₙ : ℕ → L2Operator 𝕜 μ) (T S : L2Operator 𝕜 μ),
      (∀ f : Lp 𝕜 2 μ, Tendsto (fun n => Tₙ n f) atTop (𝓝 (T f))) →
      (∀ f g : Lp 𝕜 2 μ,
        Tendsto (fun n => ⟪g, Sₙ n f⟫_𝕜) atTop (𝓝 ⟪g, S f⟫_𝕜)) →
      (∃ C : ℝ≥0, 0 < C ∧ ∃ p : ℕ → X × X → ℝ≥0,
        ∀ n, Measurable (p n) ∧
          essSup (fun z => (p n z : ℝ≥0∞)) (μ.prod μ) < (C : ℝ≥0∞) ∧
          ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ,
            Tₙ n f x = ∫ y, ((p n (x, y) : ℝ) : 𝕜) * f y ∂μ) →
      ∀ u : Lp 𝕜 2 μ,
        (∃ B : ℝ, ∀ᵐ x ∂μ, ‖u x‖ ≤ B) →
        (∃ B : ℝ, ∀ᵐ x ∂μ, ∀ n, ‖Sₙ n u x‖ ≤ B) →
        Tendsto (fun n => ∫ x, ‖Tₙ n (Sₙ n u) x - T (S u) x‖ ^ 2 ∂μ)
          atTop (𝓝 (0 : ℝ)) := by
  sorry

end OMA.S_mo_384392
