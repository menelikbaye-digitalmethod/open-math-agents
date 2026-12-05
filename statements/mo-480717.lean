import Mathlib

/-!
# Hartman uniform distribution of means (MathOverflow 480717)

Let `G` be a discrete abelian group, and equip its Pontryagin dual `G →* Circle`
with the topology of pointwise convergence and the associated Borel
`MeasurableSpace`. A sequence `g : ℕ → G` is Hartman uniformly distributed
if and only if for every finite Borel measure `σ` on `G →* Circle`, the
Cesàro averages of its Fourier transform `σ̂(g n) = ∫ χ, (χ (g n) : ℂ) ∂σ`
converge to `σ {1}`.
-/

namespace OMA.S_mo_480717

/-- The topology of pointwise convergence on `G →* Circle`. -/
noncomputable abbrev charTopSpace (G : Type*) [CommGroup G] : TopologicalSpace (G →* Circle) :=
  TopologicalSpace.induced (fun (χ : G →* Circle) (g : G) => (χ g : ℂ)) inferInstance

/-- The Borel measurable space induced by pointwise convergence on `G →* Circle`. -/
noncomputable abbrev charMeasSpace (G : Type*) [CommGroup G] : MeasurableSpace (G →* Circle) :=
  @borel (G →* Circle) (charTopSpace G)

theorem main :
    ∀ (G : Type*) [CommGroup G] (g : ℕ → G),
      let _ : TopologicalSpace (G →* Circle) := charTopSpace G
      let _ : MeasurableSpace (G →* Circle) := charMeasSpace G
      (∀ χ : G →* Circle, χ ≠ 1 →
        Filter.Tendsto
          (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (χ (g n) : ℂ))
          Filter.atTop (nhds 0)) ↔
      (∀ (σ : MeasureTheory.Measure (G →* Circle)) [MeasureTheory.IsFiniteMeasure σ],
        Filter.Tendsto
          (fun N : ℕ =>
            ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∫ χ : G →* Circle, (χ (g n) : ℂ) ∂σ)
          Filter.atTop (nhds ((σ {1}).toReal : ℂ))) := by
  sorry

end OMA.S_mo_480717
