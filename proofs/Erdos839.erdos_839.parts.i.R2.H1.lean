import OMAReductions.R_Erdos839_erdos_839_parts_i_R2
import Mathlib

-- Step Erdos839.erdos_839.parts.i.R2.H1: hypothesis H1 of reduction Erdos839.erdos_839.parts.i.R2
-- Credit: @muhuuh
-- M·n ≤ a(n) for arbitrarily large n ≥ 1 gives M ≤ a(n)/n frequently, so M ≤ limsup for every natural M;
-- an ENNReal value below ⊤ is below some natural number, hence the limsup is ⊤.

open Filter
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R2.H1 := by
  intro h a ha1 hmono hfree
  have key : ∀ M : ℕ, (M : ℝ≥0∞) ≤ atTop.limsup (fun n : ℕ => (a n : ℝ≥0∞) / n) := by
    intro M
    apply Filter.le_limsup_of_frequently_le'
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hM⟩ := h a ha1 hmono hfree M (max N 1)
    refine ⟨n, le_of_max_le_left hn, ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
    exact_mod_cast hM
  by_contra hne
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hne
  exact absurd (key M) (not_le.mpr hM)
