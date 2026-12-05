import Mathlib

namespace OMA.S_mo_510131

theorem main :
    let f : ℝ × ℝ → ℝ := fun p => p.1 * (p.2 + 1);
    f (0, 0) = 0 ∧
    ContDiffOn ℝ 1 f ((Set.Ioo (0 : ℝ) 1) ×ˢ (Set.univ : Set ℝ)) ∧
    (∀ t x : ℝ, 0 < t → t < 1 →
      ∃ e : ℝ ≃L[ℝ] ℝ,
        (e : ℝ →L[ℝ] ℝ) = fderiv ℝ (fun y : ℝ => f (t, y)) x) ∧
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ u : ℝ → ℝ,
      ContinuousOn u (Set.Ico (0 : ℝ) ε) ∧
      u 0 = 0 ∧
      ∀ t ∈ Set.Ico (0 : ℝ) ε, f (t, u t) = 0 := by
  sorry

end OMA.S_mo_510131
