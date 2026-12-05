import Mathlib

namespace OMA.S_mo_361034

open MeasureTheory ProbabilityTheory

/-- MathOverflow 361034, "is this process a Markov one?"
https://mathoverflow.net/questions/361034

Let `ξ₁, ξ₂, …` be i.i.d. real random variables with a density `p(x) > 0`, let
`ηₙ = ∑_{i ≤ n} ξᵢ²` and `ζ_t = η_{[t]} (t - [t]) · η_{[t]+1} ([t] + 1 - t)` for `t ≥ 0`.
The asker asks whether `(ζ_t)` is a Markov process: for `0 ≤ s ≤ t` and every Borel set `A`,
`P(ζ_t ∈ A | σ(ζ_r : 0 ≤ r ≤ s)) = P(ζ_t ∈ A | σ(ζ_s))` almost surely. We state that claim.
(Here `ξ i` is the `(i+1)`-st variable, so `η n = ∑_{i < n} (ξ i)²`.) -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (p : ℝ → ℝ),
    (∀ n, Measurable (ξ n)) → iIndepFun ξ P → Measurable p → (∀ x, 0 < p x) →
    (∀ n, P.map (ξ n) = volume.withDensity (fun x => ENNReal.ofReal (p x))) →
    let η : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, ξ i ω ^ 2
    let ζ : ℝ → Ω → ℝ := fun t ω =>
      η ⌊t⌋₊ ω * (t - ⌊t⌋₊) * (η (⌊t⌋₊ + 1) ω * (⌊t⌋₊ + 1 - t))
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ A : Set ℝ, MeasurableSet A →
      P[(ζ t ⁻¹' A).indicator (1 : Ω → ℝ) | ⨆ r ∈ Set.Icc 0 s, MeasurableSpace.comap (ζ r) inferInstance]
        =ᵐ[P] P[(ζ t ⁻¹' A).indicator (1 : Ω → ℝ) | MeasurableSpace.comap (ζ s) inferInstance] := by
  sorry

end OMA.S_mo_361034
