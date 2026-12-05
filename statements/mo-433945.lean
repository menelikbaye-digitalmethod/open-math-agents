import Mathlib

/-! Source: https://mathoverflow.net/questions/433945 -/

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_433945

noncomputable def deck : Measure ℝ := volume.restrict (Icc 0 1)

noncomputable def shuffle (a b x : ℝ) : ℝ :=
  if x < a then x + b - a else if x ≤ b then x - a else x

/-- Weak mixing in its Cesàro mean of absolute correlation errors form. -/
def WeakMixing (T : ℝ → ℝ) : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ (T^[k]) ⁻¹' B)).toReal - (deck A).toReal * (deck B).toReal|) /
        (n : ℝ)) atTop (𝓝 0)

/-- For any two sampled endpoints in the interior of the deck, the resulting
transformation fails weak mixing. Uniformly sampled endpoints lie in this
interior almost surely. -/
theorem main : ∀ᵐ y ∂deck, ∀ᵐ z ∂deck,
    ¬ WeakMixing (shuffle (min y z) (max y z)) := by sorry

end OMA.S_mo_433945
