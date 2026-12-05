import OMAStatements.S_mo_409105

theorem OMA.solution : type_of% @OMA.S_mo_409105.main := by
  ext y
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    apply h 0 1
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i
    fin_cases i <;> simp [Real.dist_eq] <;>
      linarith [abs_nonneg (a 0), abs_nonneg (a 1)]
  · intro hy x r hsub
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hy
    have hy0 := hy 0
    have hy1 := hy 1
    rw [Real.norm_eq_abs] at hy0 hy1
    have p1 := hsub (show ![(1:ℝ), 0] ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} by simp)
    have p2 := hsub (show ![(-1:ℝ), 0] ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} by simp)
    have p3 := hsub (show ![(0:ℝ), 1] ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} by simp)
    have p4 := hsub (show ![(0:ℝ), -1] ∈ {a : Fin 2 → ℝ | |a 0| + |a 1| ≤ 1} by simp)
    have hr : 0 ≤ r := le_trans dist_nonneg p1
    rw [Metric.mem_closedBall, dist_pi_le_iff hr] at p1 p2 p3 p4
    have a1 := p1 0
    have a2 := p2 0
    have a3 := p3 1
    have a4 := p4 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq] at a1 a2 a3 a4
    rw [abs_le] at hy0 hy1 a1 a2 a3 a4
    rw [Metric.mem_closedBall, dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;>
      linarith [hy0.1, hy0.2, hy1.1, hy1.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
