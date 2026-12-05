import OMAStatements.S_mo_491470

open Filter OMA.S_mo_491470

theorem OMA.solution : type_of% @OMA.S_mo_491470.main := by
  intro γ s A a _ hA _ _ hs approx y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J, c, hc, h⟩ := approx y (ε / 2) (half_pos hε)
  have lim := tendsto_finsetSum J (fun i _ => (hs i).const_mul (c i))
  rw [← Finset.sum_mul, hc, one_mul] at lim
  filter_upwards [Metric.tendsto_nhds.mp lim (ε / 2) (half_pos hε)] with m hm
  have bound := h (A m) (hA m)
  rw [← Real.dist_eq] at bound
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt bound hm).trans_le (by linarith))
