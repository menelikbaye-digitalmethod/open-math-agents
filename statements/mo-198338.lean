import Mathlib

namespace OMA.S_mo_198338

open MeasureTheory ProbabilityTheory

noncomputable def rademacherEmpirical {α ι : Type} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → α → ℝ) (z : Fin m → α) : ℝ :=
  ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
    Finset.univ.sup' Finset.univ_nonempty fun j : ι =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)

noncomputable def rademacherAverage {α ι : Type} [MeasurableSpace α]
    [Fintype ι] [Nonempty ι] (μ : Measure α) (m : ℕ) (g : ι → α → ℝ) : ℝ :=
  ∫ z : Fin m → α, rademacherEmpirical m g z ∂Measure.pi (fun _ => μ)

/-- MathOverflow 198338, Rademacher average based Hoeffding Inequality
https://mathoverflow.net/questions/198338

For i.i.d. random variables Z₁, ..., Zₘ with law μ and a finite nonempty class of measurable
functions gⱼ : α → [a, b], the supremum of empirical deviations sup_j (E[gⱼ(Z)] - (1/m) ∑ gⱼ(Zᵢ))
satisfies both the Rademacher-complexity Hoeffding tail bound for all ε ≥ 2 Rₘ(G) and the
high-probability bound with confidence 1 - δ for all 0 < δ ≤ 1. -/
theorem main :
    ∀ (α Ω ι : Type) [MeasurableSpace α] [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
      (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsProbabilityMeasure μ]
      (m : ℕ) (_hm : 0 < m) (Z : Fin m → Ω → α)
      (_hZm : ∀ i, Measurable (Z i)) (_hZind : iIndepFun Z P)
      (_hZlaw : ∀ i, Measure.map (Z i) P = μ)
      (g : ι → α → ℝ) (a b : ℝ) (_hab : a < b)
      (_hg : ∀ j, Measurable (g j) ∧ ∀ x, g j x ∈ Set.Icc a b),
      (∀ ε : ℝ, 2 * rademacherAverage μ m g ≤ ε →
        P.real {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty fun j : ι =>
          (∫ x, g j x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, g j (Z i ω)} ≤
          Real.exp (-2 * (m : ℝ) * (ε - 2 * rademacherAverage μ m g) ^ 2 / (b - a) ^ 2)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        1 - δ ≤ P.real {ω | (Finset.univ.sup' Finset.univ_nonempty fun j : ι =>
          (∫ x, g j x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, g j (Z i ω)) ≤
          2 * rademacherAverage μ m g +
            (b - a) * Real.sqrt (Real.log (1 / δ) / (2 * (m : ℝ)))}) := by
  sorry

end OMA.S_mo_198338
