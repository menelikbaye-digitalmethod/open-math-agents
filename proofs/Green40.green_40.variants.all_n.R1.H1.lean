import OMAReductions.R_Green40_green_40_variants_all_n_R1
import Mathlib

open Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_Green40_green_40_variants_all_n_R1.H1 := by
  intro h2
  apply ENNReal.tendsto_nhds_top
  intro M
  obtain ⟨R, hR⟩ := h2 (M + 1)
  rw [eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  have hle : (((M + 1 : ℕ)) : ℝ≥0∞) ≤ Green40.f_all r := by
    unfold Green40.f_all
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hV⟩ := hR r hr N
    refine ⟨n, hn, ?_⟩
    unfold Green40.minDensity
    refine le_iInf₂ fun V hVc => ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
    have := hV V hVc
    exact_mod_cast this
  calc (M : ℝ≥0∞) < ((M + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ Green40.f_all r := hle
