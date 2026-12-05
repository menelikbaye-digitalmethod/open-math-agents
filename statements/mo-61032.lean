import Mathlib

/-!
# Haraux-Jaffard observability of Dirichlet Laplacian eigenfunctions on the unit square

Source: https://mathoverflow.net/questions/61032 (Denis Grebenkov, 2011-04-08).

Let `A = (0, 1) × (0, 1)` be the unit square, and let `V ⊆ A` be any nonempty open subset.
Then there exists `c > 0` such that every `L²`-normalized Dirichlet Laplacian eigenfunction `u`
on `A` (`-Δ u = λ u` on `A`, `u = 0` on `∂A`, `∫_A ‖u‖² = 1`) satisfies `c ≤ ∫_V ‖u‖²`.
-/

namespace OMA.S_mo_61032

open MeasureTheory

/-- Haraux-Jaffard observability on the unit square: for any nonempty open subset `V ⊆ (0, 1)²`,
there is a uniform constant `c > 0` bounding `∫_V ‖u‖²` from below over all `L²`-normalized
Dirichlet Laplacian eigenfunctions `u` on `(0, 1)²`. -/
theorem main :
    ∀ (V : Set (ℝ × ℝ)), IsOpen V → V.Nonempty → V ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ (u : ℝ × ℝ → ℂ) (lam : ℂ),
          ContDiffOn ℝ 2 u (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
          (∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
            p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → u p = 0) →
          (∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1,
            -(deriv (fun x : ℝ => deriv (fun t : ℝ => u (t, p.2)) x) p.1 +
              deriv (fun y : ℝ => deriv (fun t : ℝ => u (p.1, t)) y) p.2) = lam * u p) →
          (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, ‖u p‖ ^ 2) = 1 →
          c ≤ ∫ p in V, ‖u p‖ ^ 2 := by
  sorry

end OMA.S_mo_61032
