import Mathlib

/-! Source: https://mathoverflow.net/questions/210671 -/

open MeasureTheory

namespace OMA.S_mo_210671

def arrival {Ω : Type} (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, G j ω

/-- An aggregation window includes its endpoint. The next retained
arrival is the first partial sum strictly beyond the window. -/
noncomputable def retainedGap {Ω : Type} (G : ℕ → Ω → ℝ) (T : Ω → ℝ)
    (h : ∀ ω, ∃ n : ℕ, T ω < arrival G (n + 1) ω) (ω : Ω) : ℝ :=
  arrival G (Nat.find (h ω) + 1) ω

/-- The CDF is a sum over disjoint first-crossing events, for a fixed
or random window. Only the joint law of the arrival sequence and
window is needed for the formula. In a renewal process G is the
sequence of iid inter-arrival times. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → Ω → ℝ) (T : Ω → ℝ),
    (∀ n, Measurable (G n)) → Measurable T →
    (∀ n ω, 0 < G n ω) → (∀ ω, 0 ≤ T ω) →
    ∀ (h : ∀ ω, ∃ n : ℕ, T ω < arrival G (n + 1) ω) (x : ℝ),
      μ {ω | retainedGap G T h ω ≤ x} =
        ∑' n : ℕ, μ {ω | arrival G n ω ≤ T ω ∧
          T ω < arrival G (n + 1) ω ∧ arrival G (n + 1) ω ≤ x} := by sorry

end OMA.S_mo_210671
