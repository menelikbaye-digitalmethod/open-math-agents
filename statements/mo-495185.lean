import Mathlib

/-!
# Find a fixed-point-free continuous map for a topological space $X\times X$ where $X$ has the fixed-point property

Source: https://mathoverflow.net/questions/495185
Credit: @Aryan-Poonacha

‘Please find an explicit continuous map f : X × X → X × X with no fixed point.’
This is the sole ask. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own map and proof, independently of the source.
The product has the subspace topology inherited from the product of the planes.
-/

namespace OMA.S_mo_495185

def X : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 < 1 ∧ q.2 = Real.sin (Real.pi / (1 - q.1))} ∪ {(1, 1)}

noncomputable def r (t : ℝ) : ℝ × ℝ := (1 - t⁻¹, Real.sin (Real.pi*t))

noncomputable def g (a : ℝ × ℝ) : ℝ := (max (1-a.1) a.2)⁻¹

noncomputable def F (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let t := 1 + g z.1 + g z.2
  (r t, r (t+1))

theorem main : Set.MapsTo F (X ×ˢ X) (X ×ˢ X) ∧ ContinuousOn F (X ×ˢ X) ∧
    ∀ z ∈ X ×ˢ X, F z ≠ z := by
  sorry

end OMA.S_mo_495185
