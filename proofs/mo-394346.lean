import OMAStatements.S_mo_394346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394346.main := by
  refine ⟨fun f t => f ((1 + Real.cos t) / 2), ?_, ?_, ?_, ?_⟩
  · intro f g
    rfl
  · intro c f
    rfl
  · intro f hf
    constructor
    · have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 + Real.cos t) / 2) :=
        (contDiff_const.add Real.contDiff_cos).div_const 2
      refine hf.comp_contDiff hg ?_
      intro t
      have h1 := Real.neg_one_le_cos t
      have h2 := Real.cos_le_one t
      constructor <;> linarith
    · intro t
      simp only [Real.cos_add_two_pi]
  · intro f g _ _ h x hx
    have h1 : (-1 : ℝ) ≤ 2 * x - 1 := by linarith [hx.1]
    have h2 : 2 * x - 1 ≤ (1 : ℝ) := by linarith [hx.2]
    have h3 := congrFun h (Real.arccos (2 * x - 1))
    simp only [Real.cos_arccos h1 h2] at h3
    have h4 : (1 + (2 * x - 1)) / 2 = x := by ring
    rw [h4] at h3
    exact h3
