import Mathlib

/-! # Compactness step in the moving-planes argument
https://mathoverflow.net/questions/418429 -/
namespace OMA.S_mo_418429
open Filter Topology

/-- Once escape to infinity has been ruled out for the negative minimizers, one can relabel a subsequence; its limit belongs to the limiting closed half-space. -/
theorem main : ∀ (d : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin (d+1))) (l : ℕ → ℝ) (μ : ℝ),
    Tendsto l atTop (𝓝 μ) → (∀ k, x k 0 < l k) →
    ¬ Tendsto (fun k => ‖x k‖) atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : EuclideanSpace ℝ (Fin (d+1)),
      z 0 ≤ μ ∧ Tendsto (x ∘ φ) atTop (𝓝 z) := by sorry
end OMA.S_mo_418429
