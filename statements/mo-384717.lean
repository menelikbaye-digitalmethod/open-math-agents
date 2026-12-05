import Mathlib

/-! Source: https://mathoverflow.net/questions/384717 -/

namespace OMA.S_mo_384717

open Set

abbrev Domain (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- An everywhere convergent real analytic power series defines a proper map if some positive-degree homogeneous coefficient uniformly dominates the corresponding power of the norm and all higher homogeneous coefficients are nonnegative. -/
theorem main : ∀ (n : ℕ) (f : Domain n → ℝ) (p : FormalMultilinearSeries ℝ (Domain n) ℝ)
    (d : ℕ) (c : ℝ), 0 < d → 0 < c →
  AnalyticOnNhd ℝ f univ →
  (∀ x, HasSum (fun k => p k (fun _ => x)) (f x)) →
  (∀ x, c * ‖x‖ ^ d ≤ p d (fun _ => x)) →
  (∀ k > d, ∀ x, 0 ≤ p k (fun _ => x)) →
  IsProperMap f := by sorry

end OMA.S_mo_384717
