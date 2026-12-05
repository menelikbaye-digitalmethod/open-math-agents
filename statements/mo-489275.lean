import Mathlib

/-!
# MathOverflow 489275, growth of iterated conditional tail means

Source: https://mathoverflow.net/questions/489275
Credit: @darylmartis

Olle asks whether a positive, continuous, unbounded random variable with a
finite moment of order 1 + δ for some δ > 0 must have conditional tail means
of at most exponential growth. We use its probability law on the real line.
A continuous distribution function corresponds to an atomless law. The
unbounded-support condition guarantees that each conditioning event has
positive probability. An eventual finite bound on log (μ_n) / n is equivalent
to the bound below: the finitely many positive indices before it can be
absorbed by enlarging the constant.
-/

namespace OMA.S_mo_489275

open MeasureTheory Set

/-- Initial mean followed by the mean conditional on being at least the
previous threshold. -/
noncomputable def tailMean (P : Measure ℝ) : ℕ → ℝ
  | 0 => ∫ x, x ∂P
  | n + 1 => let t := tailMean P n
             (∫ x in Ici t, x ∂P) / (P (Ici t)).toReal

theorem main :
    ∀ (P : Measure ℝ) [IsProbabilityMeasure P] [NullSingletonClass P],
      (∀ᵐ x ∂P, 0 < x) →
      (∀ b : ℝ, 0 < P (Ioi b)) →
      Integrable (fun x : ℝ => x) P →
      (∃ δ : ℝ, 0 < δ ∧ Integrable (fun x : ℝ => |x| ^ (1 + δ)) P) →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → Real.log (tailMean P n) ≤ C * n := by
  sorry

end OMA.S_mo_489275
