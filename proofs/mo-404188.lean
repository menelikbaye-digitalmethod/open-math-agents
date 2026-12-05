import OMAStatements.S_mo_404188
import Mathlib

-- Proves it: f(0) = c_0, so f >= 0 forces c_0 >= 0, and c_0 > 0 gives m_f <= f(0) = c_0 <= 1 <= z.
-- Hence the event lies in the hyperplane c_0 = 0, which has Lebesgue measure 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_404188
open OMA.S_mo_404188

lemma poly_zero (d : ℕ) (c : Fin (d + 1) → ℝ) : poly d c 0 = c 0 := by
  simp [poly, Fin.sum_univ_succ]

end OMA.P_mo_404188

open OMA.S_mo_404188 OMA.P_mo_404188 in
theorem OMA.solution : type_of% @OMA.S_mo_404188.main := by
  intro d _ _ z hz
  apply MeasureTheory.measure_mono_null (t := {c : Fin (d + 1) → ℝ | c 0 = 0})
  · rintro c ⟨hbox, hnn, hlt⟩
    show c 0 = 0
    by_contra hne
    have h0 := poly_zero d c
    have hpos : 0 < c 0 := lt_of_le_of_ne (h0 ▸ hnn 0) (Ne.symm hne)
    have hle : mf d c ≤ ((poly d c 0 : ℝ) : EReal) := iInf₂_le 0 (by rw [h0]; exact hpos)
    rw [h0] at hle
    have h1 : (z : EReal) < (c 0 : EReal) := lt_of_lt_of_le hlt hle
    have h2 : z < c 0 := EReal.coe_lt_coe_iff.mp h1
    linarith [(hbox 0).2]
  · rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Measure.pi_hyperplane _ 0 0
