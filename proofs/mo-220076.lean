import OMAStatements.S_mo_220076
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220076.main := by
  intro X r C R hr hC hR
  have hcoeff : ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, 4 * R t x - 3 * r ≤ r / 2 := by
    by_cases hC0 : C = 0
    · refine ⟨0, le_rfl, ?_⟩
      intro t ht x
      have h := hR t ht x
      rw [hC0, zero_mul] at h
      have hu := le_trans (le_abs_self (R t x - r)) h
      linarith
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hr0 : r ≠ 0 := ne_of_lt hr
      let A : ℝ := -r / (8 * C)
      have hA : 0 < A := by
        dsimp [A]
        exact div_pos (neg_pos.mpr hr) (by positivity)
      refine ⟨max 0 (Real.log A / r), le_max_left _ _, ?_⟩
      intro t ht x
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have htlog : Real.log A / r ≤ t := le_trans (le_max_right _ _) ht
      have hrt : r * t ≤ Real.log A := by
        have hmul := mul_le_mul_of_nonpos_left htlog (le_of_lt hr)
        calc
          r * t ≤ r * (Real.log A / r) := hmul
          _ = Real.log A := by field_simp [hr0]
      have hexp : Real.exp (r * t) ≤ A := by
        calc
          Real.exp (r * t) ≤ Real.exp (Real.log A) := (Real.exp_le_exp).mpr hrt
          _ = A := Real.exp_log hA
      have hmul : 4 * C * Real.exp (r * t) ≤ -r / 2 := by
        have h := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 4 * C)
        have hCA : 4 * C * A = -r / 2 := by
          dsimp [A]
          field_simp [ne_of_gt hCpos] <;> ring
        linarith
      have habs : R t x - r ≤ C * Real.exp (r * t) :=
        le_trans (le_abs_self _) (hR t ht0 x)
      linarith
  obtain ⟨T, hT, hc⟩ := hcoeff
  refine ⟨T, hT, ?_⟩
  intro t ht x
  have hb := hc t ht x
  refine ⟨hb, ?_⟩
  intro q h d l hq hh hd
  have hm := mul_le_mul_of_nonneg_right hb hq
  linarith
