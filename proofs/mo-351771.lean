import OMAStatements.S_mo_351771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_351771.main := by
  rintro ⟨A, hA, hb⟩
  have hz : (0 : ℂ) ∈ {z : ℂ | ‖z‖ < 1} := by simp
  obtain ⟨d, hd, h⟩ :=
    Metric.continuousWithinAt_iff.mp (hA 0 hz) 1 one_pos
  let q := min (min d 1) (Real.exp ((A 0 - 1) / 2))
  have hq : 0 < q := by
    dsimp [q]
    exact lt_min (lt_min hd one_pos) (Real.exp_pos _)
  let t := q / 2
  have ht : 0 < t := div_pos hq (by norm_num)
  have htq : t < q := by
    dsimp [t]
    linarith
  have htmin : t < min d 1 := lt_of_lt_of_le htq (min_le_left _ _)
  have htd : t < d := lt_of_lt_of_le htmin (min_le_left _ _)
  have ht1 : t < 1 := lt_of_lt_of_le htmin (min_le_right _ _)
  have hte : t < Real.exp ((A 0 - 1) / 2) :=
    lt_of_lt_of_le htq (min_le_right _ _)
  have hn : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hin : ‖(t : ℂ)‖ < 1 := hn.trans_lt ht1
  have hc := h (x := (t : ℂ)) (show (t : ℂ) ∈ {z : ℂ | ‖z‖ < 1} by exact hin)
    (by rw [dist_zero_right, hn]; exact htd)
  rw [Real.dist_eq] at hc
  have ha := (abs_lt.mp hc).1
  have hb' := hb (t : ℂ) hin (Complex.ofReal_ne_zero.mpr ht.ne')
  rw [hn, Real.log_pow] at hb'
  have hl : Real.log t < (A 0 - 1) / 2 := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_log ht]
    exact hte
  norm_num at hb'
  linarith
