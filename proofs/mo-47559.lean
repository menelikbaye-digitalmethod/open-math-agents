import OMAStatements.S_mo_47559
import Mathlib
open MeasureTheory Set OMA.S_mo_47559
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47559.main) := by
  intro h
  obtain ⟨v, hv⟩ := h (-1) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha := (hv 0).1
  rw [ae_iff] at ha
  have hn : volume (Icc (0 : ℝ) 1) = 0 := by
    apply measure_mono_null _ ha
    intro y hy hp
    have hi := (hp.1).mono_set
      (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from fun z hz => hz.1)
    have hi' := hi.const_mul (Real.exp 1)
    have bad : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 1) := by
      apply hi'.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      change ‖t ^ (-1 : ℝ)‖ ≤
        Real.exp 1 * (t ^ (-1 : ℝ) *
          Real.exp (-t^2 / 2 + 1 * (1-y) * t))
      rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
      rw [mul_left_comm, ← Real.exp_add]
      apply le_mul_of_one_le_right (inv_nonneg.mpr ht.1.le)
      apply Real.one_le_exp_iff.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) ht.1.le,
        mul_nonneg (sub_nonneg.mpr ht.2.le)
          (show 0 ≤ 1 + t by linarith [ht.1])]
    exact (lt_irrefl (-1 : ℝ))
      ((intervalIntegral.integrableOn_Ioo_rpow_iff
        (by norm_num : (0 : ℝ) < 1)).mp bad)
  norm_num [Real.volume_Icc] at hn
