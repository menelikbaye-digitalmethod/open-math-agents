import Mathlib
/-! Uniform versus non-uniform group stability.
Source: https://mathoverflow.net/questions/325574 -/
namespace OMA.S_mo_325574
open Filter
open scoped Topology
/-- Does pointwise stability imply uniform stability? Groups are written additively. -/
theorem main :
    ∀ (Γ : Type) (G : ℕ → Type) [AddGroup Γ] [∀ n, AddGroup (G n)]
      [∀ n, MetricSpace (G n)],
      (∀ n (a x y : G n), dist (a + x) (a + y) = dist x y) →
      (∀ n (a x y : G n), dist (x + a) (y + a) = dist x y) →
      (∀ φ : ∀ n, Γ → G n,
        (∀ x y, Tendsto (fun n => dist (φ n (x + y)) (φ n x + φ n y)) atTop (𝓝 0)) →
        ∃ ψ : ∀ n, Γ →+ G n, ∀ x,
          Tendsto (fun n => dist (ψ n x) (φ n x)) atTop (𝓝 0)) →
      ∀ φ : ∀ n, Γ → G n,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y,
          dist (φ n (x + y)) (φ n x + φ n y) < ε) →
        ∃ ψ : ∀ n, Γ →+ G n, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ x, dist (ψ n x) (φ n x) < ε := by sorry
end OMA.S_mo_325574
