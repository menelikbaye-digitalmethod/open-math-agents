import Mathlib

/-! # Variational problem where the end point cannot be held constant
Source: https://mathoverflow.net/questions/369461 -/
namespace OMA.S_mo_369461
/-- Conditional quadratic-penalty method: global penalized minimizers have
asymptotically correct endpoints, and compare favorably to every feasible
competitor. -/
theorem main : ∀ {E : Type*} {n : ℕ}
    (path : Set.Icc (0 : ℝ) 1 → E → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)),
    (∀ e, path ⟨0, le_rfl, zero_le_one⟩ e = 0) →
    ∀ (cost : E → ℝ), (∀ e, 0 ≤ cost e) →
    ∀ (q : ℝ → E),
    (∀ L : ℝ, 0 < L → IsMinOn
      (fun e => cost e + L * ‖path ⟨1, zero_le_one, le_rfl⟩ e - b‖ ^ 2)
      Set.univ (q L)) →
    (∃ e, path ⟨1, zero_le_one, le_rfl⟩ e = b) →
    (∀ e, path ⟨1, zero_le_one, le_rfl⟩ e = b → ∀ L : ℝ, 0 < L →
      cost (q L) ≤ cost e ∧
      ‖path ⟨1, zero_le_one, le_rfl⟩ (q L) - b‖ ^ 2 ≤ cost e / L) ∧
    Filter.Tendsto (fun L => path ⟨1, zero_le_one, le_rfl⟩ (q L))
      Filter.atTop (nhds b) := by sorry
end OMA.S_mo_369461
