import Mathlib

/-!
# Recurrence under $T$ but not $T^2$ along a sequence in minimal system

Source: https://mathoverflow.net/questions/496436
Credit: @fengerzh

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_496436

open Filter
open scoped Topology

/-- Positive expansivity for a continuous map, or ordinary two-sided
expansivity when the map is a homeomorphism. Negative iterates in the
second clause are natural iterates of the inverse. -/
def expansive {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y →
    ∃ n : ℕ, δ < dist (T^[n] x) (T^[n] y)) ∨
  (∃ h : X ≃ₜ X, (h : X → X) = T ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : X, x ≠ y → ∃ n : ℕ,
      δ < dist (T^[n] x) (T^[n] y) ∨
      δ < dist ((h.symm : X → X)^[n] x) ((h.symm : X → X)^[n] y))

/-- The proposed recurrence property in the source question. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X),
    Continuous T →
    (∀ x : X, Dense (Set.range (fun n : ℕ => T^[n] x))) →
    (∀ x : X, ∀ n : ℕ, 0 < n → T^[n] x ≠ x) →
    expansive T →
    ∀ x : X, ∃ y : X, y ≠ x ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => T^[n k] x) atTop (𝓝 x) ∧
      Tendsto (fun k => T^[2 * n k] x) atTop (𝓝 y) := by
  sorry

end OMA.S_mo_496436
