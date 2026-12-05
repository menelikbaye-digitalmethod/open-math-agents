import Mathlib

/-!
# MathOverflow 372293 — Entropy of flow and time-1 map

Source: https://mathoverflow.net/questions/372293
Credit: @Andyi955

Let `Phi = (phi_t)_{t in R}` be a continuous flow on a compact metric space `X`, and let `mu` be a
`phi_1`-invariant Borel probability measure on `X`. Then the flow-averaged measure
`nu = int_0^1 (phi_t)_* mu dt` is a `Phi`-invariant Borel probability measure.
The question asks whether the Kolmogorov-Sinai entropies `h(mu)` and `h(nu)` are equal
(where the entropy of a continuous flow with respect to a `Phi`-invariant probability measure `nu`
equals the metric entropy `h_{phi_1}(nu)` of its time-1 map by Abramov's theorem).

## Encoding

* A finite measurable partition of `X` into `m` parts is represented by its measurable index map
  `P : X → Fin m`, whose fibers `P ⁻¹' {i}` are pairwise disjoint measurable sets covering `X`
  (empty fibers contribute `0` via `Real.negMulLog 0 = 0`).
* `staticEntropy μ P` is the Shannon entropy `H_μ(P) = - ∑ a, μ(P⁻¹ {a}) log μ(P⁻¹ {a})`.
* `dynPartition T P n` is the `n`-step join `⋁_{j = 0}^{n - 1} T⁻ʲ P`.
* `partitionEntropy T μ P` is `lim_{n → ∞} (1 / n) H_μ(⋁_{j = 0}^{n - 1} T⁻ʲ P)`.
* `ksEntropy T μ : ENNReal` is the Kolmogorov-Sinai metric entropy
  `sup_P partitionEntropy T μ P` over all finite measurable partitions `P`, taking values in
  `[0, ∞]`.
* `flowAverage φ μ` is the pushforward of `volume|_{[0,1]} ⊗ μ` under `(t, x) ↦ φ t x`, which
  satisfies `(flowAverage φ μ) A = ∫⁻ t in Set.Icc 0 1, (μ.map (φ t)) A ∂volume` for every
  measurable set `A`.
-/

namespace OMA.S_mo_372293

/-- Static Shannon entropy `H_μ(P) = ∑ a, - μ(P⁻¹ {a}) log μ(P⁻¹ {a})` of a finite measurable
partition represented by a map `P : X → α` into a finite index type `α`. -/
noncomputable def staticEntropy {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : MeasureTheory.Measure X) (P : X → α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ (P ⁻¹' {a})).toReal

/-- The `n`-step dynamical refinement `⋁_{j = 0}^{n - 1} T⁻ʲ P`, sending `x` to its itinerary
`j ↦ P (T^[j] x)`. -/
def dynPartition {X α : Type*} (T : X → X) (P : X → α) (n : ℕ) : X → (Fin n → α) :=
  fun x j => P (T^[j.val] x)

/-- The metric entropy of `T` with respect to `μ` and a finite measurable partition `P`, defined as
`lim_{n → ∞} (1 / n) H_μ(⋁_{j = 0}^{n - 1} T⁻ʲ P)`. -/
noncomputable def partitionEntropy {X : Type*} [MeasurableSpace X] {m : ℕ}
    (T : X → X) (μ : MeasureTheory.Measure X) (P : X → Fin m) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => staticEntropy μ (dynPartition T P n) / (n : ℝ))

/-- The Kolmogorov-Sinai metric entropy `h_T(μ) ∈ [0, ∞]`, defined as the supremum of
`partitionEntropy T μ P` over all finite measurable partitions `P` of `X`. -/
noncomputable def ksEntropy {X : Type*} [MeasurableSpace X]
    (T : X → X) (μ : MeasureTheory.Measure X) : ENNReal :=
  ⨆ (m : ℕ) (P : X → Fin m) (_ : Measurable P),
    ENNReal.ofReal (partitionEntropy T μ P)

/-- The flow-averaged Borel measure `∫₀¹ (φ_t)_* μ dt`, defined as the pushforward of the product
measure `volume|_{[0,1]} ⊗ μ` along `(t, x) ↦ φ t x`. -/
noncomputable def flowAverage {X : Type*} [MeasurableSpace X]
    (φ : ℝ → X → X) (μ : MeasureTheory.Measure X) : MeasureTheory.Measure X :=
  ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod μ).map
    (fun p : ℝ × X => φ p.1 p.2)

/-- **MathOverflow 372293**: For a continuous flow `φ` on a compact metric space `X` and a
`φ 1`-invariant Borel probability measure `μ`, the Kolmogorov-Sinai entropy of `μ` equals the
Kolmogorov-Sinai entropy of the flow-averaged `φ`-invariant measure `∫₀¹ (φ_t)_* μ dt`. -/
theorem main :
    ∀ {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (φ : ℝ → X → X),
      Continuous (fun p : ℝ × X => φ p.1 p.2) →
      (∀ x, φ 0 x = x) →
      (∀ s t x, φ (s + t) x = φ s (φ t x)) →
      ∀ (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ],
      MeasureTheory.MeasurePreserving (φ 1) μ μ →
      ksEntropy (φ 1) μ = ksEntropy (φ 1) (flowAverage φ μ) := by
  sorry

end OMA.S_mo_372293
