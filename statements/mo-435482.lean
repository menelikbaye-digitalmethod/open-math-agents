import Mathlib

/-!
# MathOverflow 435482: the Portmanteau theorem for nets

Source: https://mathoverflow.net/questions/435482

Let `(E, d)` be a metric space, `𝒫(E)` the Borel probability measures on `E`, and `τ` the
initial topology on `𝒫(E)` induced by the maps `L_f : μ ↦ ∫ f dμ` for bounded continuous
`f : E → ℝ`. The classical Portmanteau theorem says that for a *sequence* `(μₙ)` the following
are equivalent:

1. `μₙ → μ` in `τ`;
2. `∫ f dμₙ → ∫ f dμ` for every bounded Lipschitz `f : E → ℝ`;
3. `liminf ∫ f dμₙ ≥ ∫ f dμ` for every lower semicontinuous `f : E → ℝ` bounded from below;
4. `liminf μₙ(U) ≥ μ(U)` for every open `U ⊆ E`;
5. `lim μₙ(A) = μ(A)` for every Borel `A ⊆ E` with `μ(∂A) = 0`.

The question asks whether the same equivalences hold when the sequence is replaced by a net
`(μ_d)_{d ∈ D}`. We state that they do.

Translation choices:
* A net is a map `μs : D → ProbabilityMeasure E` from a nonempty directed preorder `D`; its
  limits (and `liminf`s) are taken along the filter `atTop` on `D`.
* `tau E` is defined literally as the initial topology: the infimum over `f : E →ᵇ ℝ` of the
  topologies induced by `μ ↦ ∫ f dμ`. We do not use Mathlib's built-in topology on
  `ProbabilityMeasure E`.
* A lower semicontinuous `f` bounded below by `c` may have `∫ f dμ = +∞`. We write
  `∫ f dν = c + ∫⁻ (f - c) dν`, where the second term is a `[0, ∞]`-valued lower integral, and
  cancel the common constant `c`. Condition 3 thus reads
  `∫⁻ (f - c) dμ ≤ liminf_d ∫⁻ (f - c) dμ_d` for every lower bound `c` of `f`.
* "Bounded" in condition 2 means `|f x| ≤ C` for all `x`. "Lipschitz" means `LipschitzWith K f`
  for some `K`.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_435482

universe u v

/-- The initial topology `τ` on Borel probability measures induced by the maps
`L_f : μ ↦ ∫ f dμ`, `f ∈ C_b(E)`. -/
noncomputable abbrev tau (E : Type*) [MeasurableSpace E] [TopologicalSpace E] :
    TopologicalSpace (ProbabilityMeasure E) :=
  ⨅ f : BoundedContinuousFunction E ℝ,
    TopologicalSpace.induced (fun μ : ProbabilityMeasure E => ∫ x, f x ∂(μ : Measure E))
      inferInstance

/-- Portmanteau theorem for nets: for a net `(μ_d)_{d ∈ D}` of Borel probability measures on a
metric space `E` and a Borel probability measure `μ`, the five conditions are equivalent. -/
theorem main : ∀ (E : Type u) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (D : Type v) [Preorder D] [IsDirected D (· ≤ ·)] [Nonempty D]
    (μs : D → ProbabilityMeasure E) (μ : ProbabilityMeasure E),
    List.TFAE [
      -- 1. convergence in the initial topology `τ`
      @Tendsto D (ProbabilityMeasure E) μs atTop (@nhds (ProbabilityMeasure E) (tau E) μ),
      -- 2. convergence of integrals of bounded Lipschitz functions
      ∀ f : E → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ K, LipschitzWith K f) →
        Tendsto (fun d => ∫ x, f x ∂(μs d : Measure E)) atTop
          (𝓝 (∫ x, f x ∂(μ : Measure E))),
      -- 3. liminf inequality for lower semicontinuous functions bounded from below
      ∀ f : E → ℝ, LowerSemicontinuous f → ∀ c : ℝ, (∀ x, c ≤ f x) →
        ∫⁻ x, ENNReal.ofReal (f x - c) ∂(μ : Measure E) ≤
          liminf (fun d => ∫⁻ x, ENNReal.ofReal (f x - c) ∂(μs d : Measure E)) atTop,
      -- 4. liminf inequality for open sets
      ∀ U : Set E, IsOpen U → (μ : Measure E) U ≤ liminf (fun d => (μs d : Measure E) U) atTop,
      -- 5. convergence on Borel sets whose boundary is `μ`-null
      ∀ A : Set E, MeasurableSet A → (μ : Measure E) (frontier A) = 0 →
        Tendsto (fun d => (μs d : Measure E) A) atTop (𝓝 ((μ : Measure E) A))] := by
  sorry

end OMA.S_mo_435482
