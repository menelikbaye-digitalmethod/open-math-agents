import Mathlib

namespace OMA.S_mo_227954

/-- https://mathoverflow.net/questions/227954
For finite time and finite nonempty control spaces, pointwise minimizers
combine into a globally minimizing control. Weighted sums model integration
on a finite measure space; nonnegative weights are essential. -/
theorem main : ∀ (n k : ℕ) (g : Fin n → Fin (k+1) → ℝ) (weight : Fin n → ℝ) (hw : ∀ t, 0 ≤ weight t),
    ∃ u : Fin n → Fin (k+1),
      (∀ t v, g t (u t) ≤ g t v) ∧
      (∀ v : Fin n → Fin (k+1),
        (∑ t, weight t * g t (u t)) ≤ ∑ t, weight t * g t (v t)) := by
  sorry

end OMA.S_mo_227954
