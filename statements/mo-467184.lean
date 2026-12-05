import Mathlib

/-! # Concentration result for self-normalized empirical process
Source: https://mathoverflow.net/questions/467184 -/

namespace OMA.S_mo_467184

noncomputable def modified (s : Finset ℝ) (t : ℝ) : ℝ :=
  if t ∈ s then 1 else if t ≤ 0 then -1 else 1

noncomputable def W (n : ℕ) (f : ℝ → ℝ) (z : Fin n → ℝ) : ℝ :=
  ((∑ i, f (z i)) / n) / Real.sqrt ((∑ i, (f (z i)) ^ 2) / n)

/-- A counterexample to dropping countability: atomless symmetric laws admit a
family of finite-point modifications of one centered normalized function, and
their supremum is maximal on every sample. No finite fixed complexity constant
can make the displayed concentration inequality hold for this family. -/
theorem main :
    ∀ (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
      [MeasureTheory.NullSingletonClass μ], μ (Set.Iic 0) = ENNReal.ofReal (1/2) →
      (∀ s, Measurable (modified s) ∧
        (∫ t, modified s t ∂μ) = 0 ∧ (∫ t, modified s t ^ 2 ∂μ) = 1 ∧
        modified s =ᵐ[μ] modified ∅) ∧
      (∀ n : ℕ, 0 < n → ∀ z : Fin n → ℝ, (⨆ s : Finset ℝ, W n (modified s) z) = 1) ∧
      (∀ (E α δ θ : ℝ) (n₀ : ℕ), Real.sqrt 2 < α → 0 < δ → 0 < θ →
        ∃ (n : ℕ) (x : ℝ), n₀ ≤ n ∧ 0 < n ∧ 0 ≤ x ∧ x ≤ θ * Real.sqrt n ∧
          (MeasureTheory.Measure.pi (fun _ : Fin n => μ))
            {z | Real.sqrt n * (⨆ s : Finset ℝ, W n (modified s) z) ≥ x + α * E} >
          ENNReal.ofReal (2 * Real.exp (-x^2 / (4 * α^2 * (1 + δ))))) := by sorry

end OMA.S_mo_467184
