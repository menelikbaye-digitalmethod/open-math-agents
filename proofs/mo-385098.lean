import OMAStatements.S_mo_385098
import Mathlib

/-!
# `|1 + z|²` is positive on the open unit disc but has infimum `0` there

Positivity: `1 + z = 0` would force `|z| = 1`. Infimum: take `z = δ - 1` real with
`δ = min 1 (ε / 2)`, so `|z| = 1 - δ < 1` and `|1 + z|² = δ² ≤ δ ≤ ε / 2 < ε`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro z hz
    have hne : (1 : ℂ) + z ≠ 0 := by
      intro h
      have hz1 : z = -1 := by linear_combination h
      rw [hz1, norm_neg, norm_one] at hz
      exact lt_irrefl _ hz
    exact pow_pos (norm_pos_iff.mpr hne) 2
  · intro ε hε
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (ε / 2) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact lt_min one_pos (by linarith)
    have hδ1 : δ ≤ 1 := by
      rw [hδ]
      exact min_le_left _ _
    have hδε : δ ≤ ε / 2 := by
      rw [hδ]
      exact min_le_right _ _
    refine ⟨((δ - 1 : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    · have e : (1 : ℂ) + ((δ - 1 : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      nlinarith
