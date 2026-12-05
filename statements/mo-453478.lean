import Mathlib

/-!
# Cut convergence of independent bounded symmetric edge weights

Source: https://mathoverflow.net/questions/453478

The weighted step graphons converge almost surely in cut norm to the constant
common mean. In particular, independent uniform [0,1] weights give the constant
graphon 1/2. The result applies to every common law on [0,1], and independence
between different sizes is unnecessary. Vertex subsets represent the cut norm
of a step matrix: arbitrary measurable cuts give fractions of each cell, and the
maximum of the resulting bilinear expression is achieved at binary fractions.
-/

namespace OMA.S_mo_453478

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

abbrev Edge (n : ℕ) := { e : Fin (n + 1) × Fin (n + 1) // e.1 ≤ e.2 }
abbrev Cut (n : ℕ) := Fin (n + 1) → Bool

def weight {n : ℕ} (S T : Cut n) (e : Edge n) : ℕ :=
  (if S e.1.1 && T e.1.2 then 1 else 0) +
    (if e.1.1 ≠ e.1.2 ∧ (S e.1.2 && T e.1.1) = true then 1 else 0)

noncomputable def centeredCut {Ω : Type*} {n : ℕ} (X : Edge n → Ω → ℝ)
    (m : ℝ) (S T : Cut n) (ω : Ω) : ℝ :=
  ∑ e, (weight S T e : ℝ) * (X e ω - m)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ∀ n : ℕ, Edge n → Ω → ℝ) (m : ℝ), m ∈ Set.Icc (0 : ℝ) 1 →
      (∀ n, iIndepFun (X n) μ) →
      (∀ n e, Measurable (X n e)) →
      (∀ n e, ∀ᵐ ω ∂μ, X n e ω ∈ Set.Icc (0 : ℝ) 1) →
      (∀ n e, ∫ ω, X n e ω ∂μ = m) →
      ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ S T : Cut n, |centeredCut (X n) m S T ω| < ε * ((n : ℝ) + 1)^2 := by
  sorry

end OMA.S_mo_453478
