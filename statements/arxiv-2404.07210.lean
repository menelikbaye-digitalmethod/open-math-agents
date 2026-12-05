import Mathlib

/-!
# Largest-coefficient truncation on a hyperbolic layer

A. P. Solodov and V. N. Temlyakov,
*Sampling recovery on function classes with a structural condition*,
Section 5, estimate (5.3) in the proof of Theorem 5.1.
https://arxiv.org/abs/2404.07210

The coefficient bound (1.8) on the finite layer yields the stated
absolute-sum bound after retaining the largest v coefficients, with all
coefficients retained if the layer has fewer than v indices. The proof uses
only the layer cardinality and its coefficient bound, so its index type is arbitrary.
-/

open Finset

namespace OMA.S_arxiv_2404_07210

noncomputable def layerBound (a b : ℝ) (d j : ℕ) : ℝ :=
  (2 : ℝ) ^ (-a * (j : ℝ)) * ((max j 1 : ℕ) : ℝ) ^ (((d : ℝ) - 1) * b)

theorem main : ∀ {ι : Type} [DecidableEq ι] (layer kept : Finset ι)
    (c : ι → ℂ) (v j d : ℕ) (a b β : ℝ),
    1 ≤ d → 0 < a → 0 < β → β ≤ 1 →
    kept ⊆ layer → kept.card = min v layer.card →
    (∀ i ∈ layer \ kept, ∀ k ∈ kept, ‖c i‖ ≤ ‖c k‖) →
    (∑ i ∈ layer, ‖c i‖ ^ β) ≤ layerBound a b d j ^ β →
    (∑ i ∈ layer \ kept, ‖c i‖) ≤
      ((v : ℝ) + 1) ^ (1 - 1 / β) * layerBound a b d j := by
  sorry

end OMA.S_arxiv_2404_07210
