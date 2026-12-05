import Mathlib

/-! # What is a Fermi surface?
https://mathoverflow.net/questions/252172
-/
namespace OMA.S_mo_252172
open Set
abbrev Momentum := EuclideanSpace ℝ (Fin 3)
noncomputable def occupation (μ θ e : ℝ) : ℝ := 1 / (Real.exp ((e - μ) / θ) + 1)

theorem main : ∀ (E : ℕ → Momentum → ℝ) (μ θ : ℝ), 0 < θ → (∀ n, Continuous (E n)) →
    Prod.snd '' {p : ℕ × Momentum | occupation μ θ (E p.1 p.2) = 1 / 2} =
      ⋃ n, {k | E n k = μ} ∧
    ∀ n, IsClosed {k | E n k = μ} := by sorry
end OMA.S_mo_252172
