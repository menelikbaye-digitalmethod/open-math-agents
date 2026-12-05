import OMAStatements.S_mo_77844
import Mathlib

open OMA.S_mo_77844

theorem OMA.solution : type_of% @OMA.S_mo_77844.main := by
  intro m
  classical
  split_ifs with h
  · have hb : boundary m = 0 := by
      ext v
      simp [boundary, h]
    rw [hb, LinearMap.ker_zero, finrank_top]
    norm_num
  · have hn : boundary m ≠ 0 := by
      intro hz
      apply h
      intro j
      have hv := LinearMap.congr_fun hz (Pi.single j (1 : ℂ))
      simp [boundary, LinearMap.sum_apply, Pi.single_apply, mul_ite] at hv
      exact Units.ext (sub_eq_zero.mp hv)
    have hr := (boundary m).finrank_range_add_finrank_ker
    rw [Module.Dual.range_eq_top_of_ne_zero hn, finrank_top] at hr
    simp at hr
    omega
