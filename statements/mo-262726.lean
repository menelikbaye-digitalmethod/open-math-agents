import Mathlib
/-! # Equivalence of tail sigma-fields between two triangular arrays of Brownian motions
https://mathoverflow.net/questions/262726 -/
namespace OMA.S_mo_262726
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
abbrev Interval := Set.Icc (0 : ℝ≥0) 1
abbrev endpoint : Interval := ⟨1, by simp⟩
abbrev Rows := (n : ℕ) → Fin (n+1) → Interval → ℝ
noncomputable def rowTail (k : ℕ) : MeasurableSpace Rows := ⨆ n : {n : ℕ // k ≤ n}, MeasurableSpace.comap (fun x : Rows => x n.val) inferInstance
noncomputable def rows {Ω : Type*} (B : ℕ → ℝ≥0 → Ω → ℝ) (d : ℝ) (w : Ω) : Rows := fun _ i t => B i.val t.val w + d * (t.val : ℝ)
/-- Constant unit drift in every row (hence adapted, bounded and convergent in every Lp) already separates the laws on the row tail, using observations at time one. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → ℝ≥0 → Ω → ℝ), (∀ i, IsBrownianReal (B i) P) →
    iIndepFun (fun i w t => B i t w) P →
    ∃ A : Set Rows, (∀ k, MeasurableSet[rowTail k] A) ∧
      P (rows B 0 ⁻¹' A) = 0 ∧ P (rows B 1 ⁻¹' A) = 1 := by sorry
end
end OMA.S_mo_262726
