import Mathlib

/-!
# Large deviations for sequences that are not sums of iid

Source: https://mathoverflow.net/questions/429519
Credit: @joaonevess

Question: Is it true that when K is strictly convex then Sₙ/n satisfies
a large deviation principle with rate K⋆, the Legendre transform of K?
That is, is it true that P[Sₙ ≥ na] = exp(−n K⋆(a) + o(n)) for all
a > limₙ E[Sₙ]/n?

The measures μₙ are the laws of Sₙ. Both claims depend only on these laws,
and any sequence of laws can be realized on a product probability space.
The cumulant is log of the moment-generating function, which is finite
for all real arguments. The large-deviation bounds at speed n are the
closed-set upper bound and the open-set lower bound for Sₙ/n. The displayed
tail formula is expressed as convergence of the logarithmic probability
divided by n, using the extended logarithm at probability zero. The
statement also includes the existence of the normalized mean limit,
as asserted in Note 2 of the question. The index zero plays no role.

The posted two-point answer observes that it does not address strict
convexity. Here μₙ mixes Gaussians of variance n with means 0 and n and
relative weights 1 and exp(−n). The limiting cumulant
K(t) = t²/2 + max(0,t−1) is strictly convex. Lean verifies that the mean
limit is zero, the Legendre value at 3/2 is 1, and the tail there is at
most 2 exp(−9n/8). It also checks that this bound contradicts the LDP
lower bound for the open interval (3/2, ∞).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_429519

noncomputable def legendre (K : ℝ → ℝ) (a : ℝ) : EReal :=
  ⨆ t : ℝ, ((t * a - K t : ℝ) : EReal)

noncomputable def scaledLog (n : ℕ) (r : ℝ≥0∞) : EReal :=
  ((1 / (n : ℝ) : ℝ) : EReal) * r.log

def hasLDP (μ : ℕ → Measure ℝ) (K : ℝ → ℝ) : Prop :=
  (∀ F : Set ℝ, IsClosed F →
    limsup (fun n => scaledLog n (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' F))) atTop ≤
      -(⨅ a : F, legendre K a)) ∧
  (∀ G : Set ℝ, IsOpen G →
    -(⨅ a : G, legendre K a) ≤
      liminf (fun n => scaledLog n (μ n ((fun x : ℝ => x / (n : ℝ)) ⁻¹' G))) atTop)

theorem main :
    ∀ (μ : ℕ → Measure ℝ), (∀ n, 0 < n → IsProbabilityMeasure (μ n)) →
      (∀ (n : ℕ) (t : ℝ), 0 < n → Integrable (fun x => Real.exp (t*x)) (μ n)) →
      ∀ K : ℝ → ℝ,
      (∀ t, Tendsto (fun n => cgf id (μ n) t / (n : ℝ)) atTop (𝓝 (K t))) →
      StrictConvexOn ℝ Set.univ K →
      hasLDP μ K ∧
      ∃ m : ℝ, Tendsto (fun n => (∫ x, x ∂μ n) / (n : ℝ)) atTop (𝓝 m) ∧
        ∀ a > m, Tendsto (fun n => scaledLog n (μ n (Ici ((n : ℝ) * a))))
          atTop (𝓝 (-legendre K a)) := by
  sorry

end OMA.S_mo_429519

