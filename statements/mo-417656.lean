import Mathlib

/-!
# Does convergence of drifted Brownian motion imply convergence of expectation?

Source: https://mathoverflow.net/questions/417656
Credit: @harryxo

For continuous nonincreasing functions fε on the nonnegative reals with fε(0) = 1
and limit 0 at infinity, assume fε(t) is nonincreasing in ε and has pointwise
limit f(t) as ε decreases to zero. Starting from a positive random variable X₀
independent of a Brownian motion W, form Xε = X₀ + W - 1 + fε and X = X₀ + W - 1 + f.
Does the difference of the expectations of exp(-∫ (Xε)⁻ / ε) and
exp(-∫ X⁻ / ε) tend to zero for Lebesgue-almost every nonnegative terminal time?

Formalization notes
* Brownian motion uses Mathlib's `IsBrownianReal`, with time in `ℝ≥0`. Independence
  of X₀ from the entire process is independence from the random function ω ↦ W(·, ω).
* The occupation integral uses real Lebesgue measure on [0,t], where `toNNReal`
  is the canonical identification of nonnegative real times. The negative part is
  `max (-x) 0`, and the outer integral is expectation under the probability measure.
* The parameter limit is a right-hand limit. All assumptions on its family are
  restricted to positive ε. The conclusion uses Lebesgue measure on the nonnegative
  half-line, as asked in the source.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace OMA.S_mo_417656

/-- The integral of the negative part of the drifted path on the time interval. -/
noncomputable def occupation {Ω : Type*} (X₀ : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (g : ℝ≥0 → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Icc 0 t, max (-(X₀ ω + W s.toNNReal ω - 1 + g s.toNNReal)) 0

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X₀ : Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (fε : ℝ → ℝ≥0 → ℝ) (f : ℝ≥0 → ℝ)
    (hX₀ : Measurable X₀) (hpos : ∀ᵐ ω ∂P, 0 < X₀ ω)
    (hW : IsBrownianReal W P) (hIndep : IndepFun X₀ (fun ω s => W s ω) P)
    (hcontinuous : ∀ ε > 0, Continuous (fε ε)) (hdecreasing : ∀ ε > 0, Antitone (fε ε))
    (hzero : ∀ ε > 0, fε ε 0 = 1) (hinfty : ∀ ε > 0, Tendsto (fε ε) atTop (𝓝 0))
    (hparam : ∀ s, AntitoneOn (fun ε => fε ε s) (Ioi 0))
    (hrange : ∀ s, f s ∈ Icc 0 1)
    (hlimit : ∀ s, Tendsto (fun ε => fε ε s) (𝓝[>] 0) (𝓝 (f s))),
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      Tendsto (fun ε =>
        (∫ ω, Real.exp (-(occupation X₀ W (fε ε) t ω) / ε) ∂P) -
        (∫ ω, Real.exp (-(occupation X₀ W f t ω) / ε) ∂P))
        (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_417656
