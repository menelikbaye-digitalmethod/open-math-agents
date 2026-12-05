import Mathlib

/-!
# Converse of Itô's formula (one-dimensional)

Source: https://mathoverflow.net/questions/435897
-- Credit: @max-otc

Claim (as asked): let `f, g, h : ℝ → ℝ` be continuous and `B` a real Brownian motion. Suppose
almost surely, for all `u ≥ 0`,
`f(B_u) = f(B_0) + ∫_0^u g(B_r) dB_r + (1/2) ∫_0^u h(B_r) dr`.
Then `f` is `C²`, `f' = g` and `f'' = h`.

Conventions:
* Brownian motion `B : ℝ≥0 → Ω → ℝ` has measurable coordinates, almost surely continuous paths,
  and for `s ≤ t` the increment `B t - B s` is `N(0, t - s)` and independent of
  `σ(B u : u ≤ s)`. The starting point `B 0` is arbitrary.
* The Itô integral `∫_0^u g(B_r) dB_r` is not in Mathlib. It is encoded by a process `I` with
  almost surely continuous paths such that, for each `u`, `I u` is the limit in probability of the
  left-endpoint Riemann sums along the dyadic partitions of `[0, u]`. For the continuous adapted
  integrand `g ∘ B` this characterizes the Itô integral up to indistinguishability.
* `∫_0^u h(B_r) dr` is the pathwise interval integral.
-/

namespace OMA.S_mo_435897

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

/-- `B` is a real Brownian motion on `(Ω, P)` (arbitrary starting point `B 0`). -/
def IsBrownianMotion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t, Measurable (B t)) ∧
  (∀ᵐ ω ∂P, Continuous fun t => B t ω) ∧
  (∀ s t : ℝ≥0, s ≤ t →
    P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s)) ∧
  (∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (⨆ u ≤ s, MeasurableSpace.comap (B u) inferInstance) P)

/-- Left-endpoint Riemann sum of `g(B) dB` over the `2^n`-step dyadic partition of `[0, u]`. -/
noncomputable def itoSum {Ω : Type} (g : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    g (B (u * (k : ℝ≥0) / 2 ^ n) ω) *
      (B (u * ((k : ℝ≥0) + 1) / 2 ^ n) ω - B (u * (k : ℝ≥0) / 2 ^ n) ω)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (f g h : ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ),
      Continuous f → Continuous g → Continuous h →
      IsBrownianMotion P B →
      (∀ᵐ ω ∂P, Continuous fun u => I u ω) →
      (∀ u : ℝ≥0, TendstoInMeasure P (fun n => itoSum g B u n) atTop (I u)) →
      (∀ᵐ ω ∂P, ∀ u : ℝ≥0,
        f (B u ω) = f (B 0 ω) + I u ω
          + (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..(u : ℝ), h (B r.toNNReal ω)) →
      ContDiff ℝ 2 f ∧ deriv f = g ∧ deriv (deriv f) = h := by
  sorry

end OMA.S_mo_435897
