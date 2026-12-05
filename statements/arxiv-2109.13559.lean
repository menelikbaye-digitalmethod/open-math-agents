import Mathlib

/-! Global stabilization question in arXiv:2109.13559 for the actual
time-periodic system (1),(8). The frequency threshold is independent of
the initial data, as required for a global design. -/
namespace OMA.S_arxiv_2109_13559
open Filter Set
open scoped Topology

noncomputable def feedback (ω t y k : ℝ) : ℝ :=
  -k*y - y*Real.sqrt ω*Real.sin (ω*t)

theorem main : ∀ a b : ℝ, b ≠ 0 → ∃ Ω > (0:ℝ), ∀ ω > Ω,
    ∀ t₀ y₀ k₀ : ℝ, ∃ y k : ℝ → ℝ, y t₀ = y₀ ∧ k t₀ = k₀ ∧
    (∀ t ∈ Ici t₀, HasDerivWithinAt y (a*y t + b*feedback ω t (y t) (k t)) (Ici t₀) t ∧
      HasDerivWithinAt k ((y t)^2 * Real.sqrt ω * Real.cos (ω*t)) (Ici t₀) t) ∧
    Tendsto y atTop (𝓝 0) ∧ ∃ M : ℝ, ∀ t ∈ Ici t₀,
      |k t| ≤ M ∧ |feedback ω t (y t) (k t)| ≤ M := by sorry

end OMA.S_arxiv_2109_13559
