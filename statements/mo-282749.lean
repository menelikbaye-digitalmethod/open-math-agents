import Mathlib

/-!
# A two-timescale iteration for a stationary point on the diagonal

Source: https://mathoverflow.net/questions/282749
Credit: @dzako

The final question asks whether the displayed iteration is guaranteed to find a
stationary point on the diagonal. We express convergence of the pair to that
diagonal point. The first update has the plus sign in the source. The step
sizes are positive and their ratio tends to zero. Separate nonconvexity means
that the objective is not convex in either variable separately.
-/

namespace OMA.S_mo_282749

open Filter Topology

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def grad₁ {n : ℕ} (F : Space n → Space n → ℝ)
    (x y : Space n) : Space n := fun i =>
  deriv (fun t : ℝ => F (x + Pi.single i t) y) 0

noncomputable def iterate {n : ℕ} (F : Space n → Space n → ℝ) (α β : ℕ → ℝ)
    (init : Space n × Space n) : ℕ → Space n × Space n
  | 0 => init
  | t + 1 =>
    let (x, y) := iterate F α β init t
    (x + α t • grad₁ F x y, (1 - β t) • y + β t • x)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ F : Space n → Space n → ℝ,
      (∀ x y, 0 ≤ F x y) →
      (¬ ∀ y, ConvexOn ℝ Set.univ (fun x => F x y)) →
      (¬ ∀ x, ConvexOn ℝ Set.univ (F x)) →
      (∀ y, Differentiable ℝ (fun x => F x y)) →
      ∀ α β : ℕ → ℝ, (∀ t, 0 < α t) → (∀ t, 0 < β t) →
      Tendsto (fun t => β t / α t) atTop (𝓝 0) →
      ∀ init, ∃ θ, grad₁ F θ θ = 0 ∧ Tendsto (iterate F α β init) atTop (𝓝 (θ, θ)) := by
  sorry

end OMA.S_mo_282749
