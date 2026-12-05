import Mathlib

/-!
# Estimate of Wasserstein distance and flow of vector fields under particular assumptions

Source: https://mathoverflow.net/questions/413149
Credit: @harryxo

Jun asks whether, for a compactly supported absolutely continuous probability measure and
Lipschitz vector fields, the first Wasserstein distance from the perturbed pushforward to
that measure has an improved bound when the unperturbed flow preserves the measure and the
perturbation is supported in a region ω. In particular, can the bound become small when ω
has small measure, at a fixed positive time?

Formalization notes:
* `Space n` is Euclidean n-space, and `wassersteinOne` is the infimum of the integrated
  distance over all couplings. The nonnegative extended integral also defines the cost
  before finiteness is established.
* `IsFlow` gives the joint continuity, initial condition, and trajectory equation of
  the flow of a Lipschitz field. Invariance is used for the unperturbed flow from time
  zero through the time of observation.
* For `L = Lv + Lu`, the bound is `t * exp (L * t)` times the mean norm of the
  perturbation under the invariant measure. If `B` bounds the perturbation on the compact
  support of the measure, this is at most `t * exp (L * t) * B * μ ω`. The second
  conjunct makes the small-volume conclusion uniform over regions with `n`, `μ`, `t`,
  and the field bounds fixed. Time zero is included as well.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMA.S_mo_413149

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def wassersteinOne {n : ℕ} (μ ν : Measure (Space n)) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (Space n × Space n) //
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ xy, edist xy.1 xy.2 ∂π.1

def IsFlow {n : ℕ} (F : ℝ → Space n → Space n) (w : Space n → Space n) : Prop :=
  Continuous (Function.uncurry F) ∧ (∀ x, F 0 x = x) ∧
    ∀ t x, HasDerivAt (fun s ↦ F s x) (w (F t x)) t

theorem main : ∀ (n : ℕ) (μ : Measure (Space n)) [IsProbabilityMeasure μ],
    μ ≪ volume → IsCompact μ.support →
    ∀ (Lv Lu B : ℝ≥0) (t : ℝ), 0 ≤ t →
    let C := ENNReal.ofReal (t * Real.exp (((Lv + Lu : ℝ≥0) : ℝ) * t))
    (∀ (v u : Space n → Space n), LipschitzWith Lv v → LipschitzWith Lu u →
      ∀ (p q : ℝ → Space n → Space n), IsFlow p v → IsFlow q (v + u) →
        (∀ s ∈ Icc 0 t, μ.map (p s) = μ) →
        wassersteinOne (μ.map (q t)) μ ≤ C * (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) ∧
        ∀ ω : Set (Space n), tsupport u ⊆ ω →
          (∀ x ∈ μ.support, ‖u x‖ ≤ (B : ℝ)) →
          wassersteinOne (μ.map (q t)) μ ≤ C * (B : ℝ≥0∞) * μ ω) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ ω : Set (Space n), MeasurableSet ω → volume ω < δ → C * (B : ℝ≥0∞) * μ ω < ε) := by
  sorry

end OMA.S_mo_413149
