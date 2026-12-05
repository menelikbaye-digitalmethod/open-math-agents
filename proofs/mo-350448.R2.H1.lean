import OMAReductions.R_mo_350448_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_mo_350448_R2.H1 := by
  unfold OMA.R_mo_350448_R2.H1
  rintro ⟨a, b, ha, h⟩
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  refine ⟨1 / (a : ℝ), (b : ℝ) + 2, by positivity, ?_, fun G _ _ => ?_⟩
  · have : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one ha0]
      exact_mod_cast ha
    linarith
  · obtain ⟨h1, h2⟩ := h G
    have hN : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsN : 0 < Real.sqrt (Fintype.card G : ℝ) := Real.sqrt_pos.mpr hN
    have hs0 : (0 : ℝ) ≤ (OMA.S_mo_350448.Sid G : ℝ) := Nat.cast_nonneg _
    have h1' : (Fintype.card G : ℝ) ≤ ((a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ)) ^ 2 := by
      rw [mul_pow]
      exact_mod_cast h1
    have h2' : (OMA.S_mo_350448.Sid G : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (Fintype.card G : ℝ) := by
      exact_mod_cast h2
    have k1 : Real.sqrt (Fintype.card G : ℝ) ≤ (a : ℝ) * (OMA.S_mo_350448.Sid G : ℝ) := by
      have := Real.sqrt_le_sqrt h1'
      rwa [Real.sqrt_sq (by positivity)] at this
    have k2 : (OMA.S_mo_350448.Sid G : ℝ) ≤ (b : ℝ) * Real.sqrt (Fintype.card G : ℝ) := by
      have := Real.sqrt_le_sqrt h2'
      rwa [Real.sqrt_sq hs0, Real.sqrt_mul (by positivity), Real.sqrt_sq hb0] at this
    constructor
    · rw [le_div_iff₀ hsN, one_div_mul_eq_div, div_le_iff₀ ha0]
      linarith [mul_comm (a : ℝ) (OMA.S_mo_350448.Sid G : ℝ)]
    · rw [div_le_iff₀ hsN]
      nlinarith
