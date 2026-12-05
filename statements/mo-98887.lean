import Mathlib

/-!
# Computing path-space Wasserstein distance by finite time grids

Source: https://mathoverflow.net/questions/98887
Credit: @romechenko

For the L²-in-time cost, the joint laws at a finite time grid give an
approximation with an explicit error under a mean-square increment
bound. The grid cost keeps the joint law of each process, including
temporal correlations. For constant coefficients and deterministic
initial values, the optimal cost has a direct formula.
-/

open MeasureTheory

namespace OMA.S_mo_98887

abbrev Path := C(ℝ, ℝ)

noncomputable local instance : MeasurableSpace Path := borel Path

noncomputable def transport {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    (cost : X × X → ℝ) : ℝ :=
  Real.sqrt (sInf {c : ℝ | ∃ γ : Measure (X × X), IsProbabilityMeasure γ ∧
    γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧
      Integrable cost γ ∧ c = ∫ z, cost z ∂γ})

noncomputable def pathCost (T : ℝ) (z : Path × Path) : ℝ :=
  ∫ t in (0 : ℝ)..T, (z.1 t - z.2 t) ^ 2

noncomputable def gridLaw (T : ℝ) (n : ℕ) (μ : Measure Path) : Measure (Fin n → ℝ) :=
  μ.map (fun f i => f ((i.val : ℝ) * T / n))

noncomputable def gridCost (T : ℝ) (n : ℕ) (z : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  T / n * ∑ i : Fin n, (z.1 i - z.2 i) ^ 2

def IncrementBound (T C : ℝ) (μ : Measure Path) : Prop :=
  Integrable (fun f : Path => (f 0) ^ 2) μ ∧
    ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      Integrable (fun f : Path => (f s - f t) ^ 2) μ ∧
      (∫ f : Path, (f s - f t) ^ 2 ∂μ) ≤ C * |s - t|

noncomputable def constantLaw (μ : Measure Path) (x b σ : ℝ) : Measure Path :=
  μ.map (fun f => ⟨fun t => x + b * t + σ * f t, by fun_prop⟩)

theorem main :
    (∀ (T C D : ℝ) (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      0 < T → 0 ≤ C → 0 ≤ D → IncrementBound T C μ → IncrementBound T D ν →
      ∀ n : ℕ, 0 < n →
        |transport μ ν (pathCost T) -
          transport (gridLaw T n μ) (gridLaw T n ν) (gridCost T n)| ≤
            (Real.sqrt C + Real.sqrt D) * T / Real.sqrt (2 * (n : ℝ))) ∧
    (∀ (T : ℝ) (W : Measure Path) [IsProbabilityMeasure W],
      0 < T →
      (∀ t ∈ Set.Icc 0 T, Integrable (fun f : Path => (f t) ^ 2) W ∧
        (∫ f : Path, f t ∂W) = 0 ∧ (∫ f : Path, (f t) ^ 2 ∂W) = t) →
      ∀ x y b c σ τ : ℝ, 0 ≤ σ → 0 ≤ τ →
        transport (constantLaw W x b σ) (constantLaw W y c τ) (pathCost T) =
          Real.sqrt (∫ t in (0 : ℝ)..T, ((x - y) + (b - c) * t) ^ 2 + (σ - τ) ^ 2 * t)) := by
  sorry

end OMA.S_mo_98887
