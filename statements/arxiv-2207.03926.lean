import Mathlib

/-!
# The left-skewed Gumbel distribution of random persistence diagrams

Source: https://arxiv.org/abs/2207.03926 (Omer Bobrowski, Primoz Skraba, On the universality of
random persistence diagrams; subsection "A candidate distribution" (the displayed CDF/PDF of
LGumbel and the remark right after the LGumbel conjecture) and section "Applications"
(the p-value formula of "Hypothesis testing" and the formula for π_min in "Infinite cycles"))

> We denote the left-skewed Gumbel distribution by LGumbel, whose CDF and PDF are given by
> F(x) = 1 − e^{−e^x}, and f(x) = e^{x − e^x}.
> [...] Note that if Z is an LGumbel random variable, then e^Z is a standard exponential random
> variable (i.e., Exponential(1)).
> [...] p-value_i = P(ℓ(p_i) ≥ x | H_0^{(i)}) = e^{−e^x}.
> [...] π_min(x) = ℓ^{−1}(F^{−1}(1 − x)) = ℓ^{−1}(log log(1/x)).

What is stated: the facts about the LGumbel distribution that the paper uses. The measure with
density f(x) = e^{x − e^x} with respect to Lebesgue measure is a probability measure, its CDF is
F(x) = 1 − e^{−e^x} (so the displayed F and f describe the same distribution), its upper tail is
P(Z ≥ x) = e^{−e^x} (the p-value formula), the image of this distribution under
x ↦ e^x is the Exponential(1) distribution, and F^{−1}(1 − x) = log log(1/x) for 0 < x < 1
(stated as F(log log(1/x)) = 1 − x). The conjectures of the paper (that ℓ-values of random
persistence diagrams follow LGumbel) are not stated here.

Conventions: LGumbel is `volume.withDensity` of `ENNReal.ofReal ∘ f` on ℝ (Lebesgue measure);
"Z ~ LGumbel ⇒ e^Z ~ Exponential(1)" is the pushforward identity `lgumbel.map Real.exp =
ProbabilityTheory.expMeasure 1` (Mathlib's exponential distribution of rate 1);
probabilities are values of the measure in `ℝ≥0∞`; log is `Real.log`.
-/

namespace OMA.S_arxiv_2207_03926

open MeasureTheory

/-- The LGumbel probability density `f(x) = e^{x − e^x}`. -/
noncomputable def lgumbelPDF (x : ℝ) : ℝ := Real.exp (x - Real.exp x)

/-- The LGumbel cumulative distribution function `F(x) = 1 − e^{−e^x}`. -/
noncomputable def lgumbelCDF (x : ℝ) : ℝ := 1 - Real.exp (-Real.exp x)

/-- The LGumbel distribution: Lebesgue measure on ℝ with density `f`. -/
noncomputable def lgumbel : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (lgumbelPDF x))

theorem main :
    IsProbabilityMeasure lgumbel ∧
    (∀ x : ℝ, lgumbel (Set.Iic x) = ENNReal.ofReal (lgumbelCDF x)) ∧
    (∀ x : ℝ, lgumbel (Set.Ici x) = ENNReal.ofReal (Real.exp (-Real.exp x))) ∧
    lgumbel.map Real.exp = ProbabilityTheory.expMeasure 1 ∧
    (∀ x : ℝ, 0 < x → x < 1 → lgumbelCDF (Real.log (Real.log (1 / x))) = 1 - x) := by
  sorry

end OMA.S_arxiv_2207_03926
