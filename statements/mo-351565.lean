import Mathlib

/-!
# Functions that are almost (left-) continuous almost everywhere

Source: https://mathoverflow.net/questions/351565
Credit: @jaredwilder

READING CHOICES
- We formalize the source question asking whether every measurable function has its defined property.
- T ranges over positive real interval lengths. The universal assertion must cover every such T.
- A function on [0,T] is represented by a measurable real-valued function on the ambient real line; only its restriction to [0,T] is tested.
- Null exceptional sets A and N are interpreted with Lebesgue measure restricted to the interval [0,T].
- The exceptional set N may depend on t and epsilon, exactly as in the question.
- The left neighborhood is (t-delta,t], intersected with the domain, including the endpoint t.
- The disproof constructs a compact subset of irrational points in [0,1] having positive Lebesgue measure, and uses its indicator function.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_351565

def AlmostLeftContinuousAE (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ A : Set ℝ,
    (volume : Measure ℝ) (A ∩ Set.Icc 0 T) = 0 ∧
    ∀ t : ℝ, t ∈ Set.Icc 0 T → t ∉ A →
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∃ N : Set ℝ,
          (volume : Measure ℝ) (N ∩ Set.Icc 0 T) = 0 ∧
          ∀ s : ℝ, s ∈ Set.Icc 0 T →
            t - δ < s → s ≤ t → s ∉ N → |f t - f s| < ε

/-- The universal assertion posed in the original source question. -/
theorem main :
    ∀ (T : ℝ), 0 < T → ∀ f : ℝ → ℝ, Measurable f → AlmostLeftContinuousAE T f := by
  sorry

end OMA.S_mo_351565
