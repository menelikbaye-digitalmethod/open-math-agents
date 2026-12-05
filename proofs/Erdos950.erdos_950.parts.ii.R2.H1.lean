import OMAReductions.R_Erdos950_erdos_950_parts_ii_R2
import Mathlib

-- Step Erdos950.erdos_950.parts.ii.R2.H1: hypothesis H1 of reduction Erdos950.erdos_950.parts.ii.R2
-- Credit: @muhuuh
-- Casting the rational sums to ℝ gives M ≤ f(n) for arbitrarily large n, so M ≤ limsup f for every
-- natural M; an EReal value below ⊤ lies below some real r < M, a contradiction.

open Filter

theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_ii_R2.H1 := by
  intro h
  have key : ∀ M : ℕ, ((M : ℝ) : EReal) ≤ atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) := by
    intro M
    apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hM⟩ := h M N
    refine ⟨n, hn, ?_⟩
    have hQ : ((M : ℚ) : ℝ) ≤ ((_ : ℚ) : ℝ) := Rat.cast_le.mpr hM
    have hR : (M : ℝ) ≤ Erdos950.f n := by
      unfold Erdos950.f
      push_cast at hQ
      exact hQ
    exact EReal.coe_le_coe_iff.mpr hR
  by_contra hne
  have hlt : atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨r, hr1, _⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨M, hM⟩ := exists_nat_gt r
  have h1 : ((r : ℝ) : EReal) < ((M : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hM
  exact lt_irrefl _ (lt_of_le_of_lt (key M) (hr1.trans h1))
