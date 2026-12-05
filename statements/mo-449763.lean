import Mathlib

/-!
# On the conditions of convergence in the generalized Riemann-Lebesgue lemma

Source: https://mathoverflow.net/questions/449763 (Oliver Díaz, 29 June 2023)
Credit: @sobrien032

Question (MathOverflow 449763). Here `m` is Lebesgue measure, and `g` has the mean value
`I(g) = lim_{T → ∞} (1/T) ∫_0^T g(t) dt` (display (1) of the question). The asker writes:

> I would like to know if there is a counter example to Theorem I if the assumption
> $g\in L_\infty([0,\infty),m)$ is relaxed while maintaining the integrability assumption for
> $f$. To be more precise and to simplify matters,
>
> Are there measurable functions $g$ and $f$, such that,
>
> - $g$ is $1$-periodic, $g\in L_1([0,1],m)\setminus L_\infty([0,1],m)$,
> - $f\in L_1(\mathbb{R},m)$
> - for any $\lambda>0$, $t\mapsto f(t) g(\lambda t)\in L_1(\mathbb{R},m),$
>
> but either $I(f; g)=\lim_{\lambda\rightarrow\infty}\int^\infty_0 f(t) g(t\lambda)\,dt$ does not
> exists (as a real number), or if it does, $I(f; g)\neq I(g) \int^\infty_0 f$.

`main` states the affirmative answer: such a pair `g`, `f` exists.

Conventions and readings:
* `m` is Lebesgue measure on `ℝ`, Mathlib's `volume`. The functions are real-valued: the question
  asks whether the limit exists "as a real number".
* "measurable" is Lebesgue measurability, `NullMeasurable _ volume` (measurability with respect
  to the completion of the Borel σ-algebra under Lebesgue measure).
* "`g` is `1`-periodic" is `Function.Periodic g 1`, that is `g (x + 1) = g x` for every real `x`,
  as in the question's own description of `P`-periodicity ("`g(x+P)=g(x)` for all `x`").
* `g ∈ L_1([0,1],m)` is `IntegrableOn g (Icc 0 1)`. `g ∉ L_∞([0,1],m)` is
  `¬ MemLp g ⊤ (volume.restrict (Icc 0 1))`; since `g` is integrable, hence a.e. strongly
  measurable, on `[0, 1]`, this says exactly that `g` is not essentially bounded on `[0, 1]`.
* `f ∈ L_1(ℝ,m)` is `Integrable f`. The third condition is required for every real `λ > 0`.
* `halfLineDilationIntegral f g λ` is `∫_0^∞ f(t) g(λ t) dt`, the integral over `Ioi 0` (the
  point `0` is Lebesgue-null, so this is the integral over `[0, ∞)`); `g(tλ) = g(λt)`. For
  `λ > 0` the integrand is integrable on `ℝ` by the third condition, so this Bochner integral is
  the Lebesgue integral of the question. `I(f; g)` is its limit as the real number `λ` tends to
  `∞` (`Filter.atTop`).
* `runningMean g T` is `(1/T) ∫_0^T g(t) dt`, an interval integral; `I(g)` is its limit as
  `T → ∞`. For a `1`-periodic `g` that is integrable on a period this limit exists.
* "`I(f; g)` does not exist (as a real number)" is: there is no real `L` such that
  `halfLineDilationIntegral f g λ → L` as `λ → ∞`. "If it does, `I(f; g) ≠ I(g) ∫_0^∞ f`" is: that
  limit `L` exists, the mean value `M = I(g)` exists, and `L ≠ M * ∫_0^∞ f`, where
  `∫_0^∞ f` is the integral of `f` over `Ioi 0`.
* Not stated: the background results (Kahane's Theorem I, Corollary I and Theorem II, quoted in
  the question as context), and the closing sentence "If any body knowns a counter example or may
  be able to build one, that would also be fantastic!", which asks for the same pair.
-/

namespace OMA.S_mo_449763

open MeasureTheory Filter Set Topology

/-- `∫_0^∞ f(t) g(λ t) dt`; its limit as `λ → ∞` is `I(f; g)` of the question. -/
noncomputable def halfLineDilationIntegral (f g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), f t * g (lam * t)

/-- `(1/T) ∫_0^T g(t) dt`; its limit as `T → ∞` is the mean value `I(g)` of the question. -/
noncomputable def runningMean (g : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, g t

/-- There are a `1`-periodic `g ∈ L_1([0,1]) \ L_∞([0,1])` and an `f ∈ L_1(ℝ)` such that every
`t ↦ f(t) g(λ t)`, `λ > 0`, is integrable on `ℝ`, but either `I(f; g)` does not exist as a real
number, or it exists and differs from `I(g) ∫_0^∞ f`. -/
theorem main :
    ∃ g f : ℝ → ℝ,
      NullMeasurable g volume ∧ NullMeasurable f volume ∧
      Function.Periodic g 1 ∧
      IntegrableOn g (Icc 0 1) volume ∧ ¬ MemLp g ⊤ (volume.restrict (Icc 0 1)) ∧
      Integrable f volume ∧
      (∀ lam : ℝ, 0 < lam → Integrable (fun t => f t * g (lam * t)) volume) ∧
      ((¬ ∃ L : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L)) ∨
        ∃ L M : ℝ, Tendsto (halfLineDilationIntegral f g) atTop (𝓝 L) ∧
          Tendsto (runningMean g) atTop (𝓝 M) ∧
          L ≠ M * ∫ t in Ioi (0 : ℝ), f t) := by
  sorry

end OMA.S_mo_449763
