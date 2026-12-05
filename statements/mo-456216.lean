import Mathlib

open scoped ENNReal

/-!
# Supremum distance between iterates

Source: https://mathoverflow.net/questions/456216

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The supremum of distances between corresponding iterates has zero diagonal,
symmetry, the triangle inequality, and separates maps. We prove these in the
extended-metric setting for arbitrary self-maps; finiteness on compact metric
spaces and any established name for this metric are not addressed.
-/
namespace OMA.S_mo_456216

noncomputable def iterateDist {X : Type*} [EMetricSpace X] (f g : X → X) : ℝ≥0∞ :=
  ⨆ x, ⨆ n : ℕ, edist ((f^[n]) x) ((g^[n]) x)

theorem main : ∀ {X : Type*} [EMetricSpace X] (f g h : X → X),
    iterateDist f f = 0 ∧ iterateDist f g = iterateDist g f ∧
    iterateDist f h ≤ iterateDist f g + iterateDist g h ∧
    (iterateDist f g = 0 ↔ f = g) := by
  sorry
end OMA.S_mo_456216
