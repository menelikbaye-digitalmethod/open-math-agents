import OMAReductions.R_wp_gnrs_conjecture_R1

theorem OMA.solution : OMA.R_wp_gnrs_conjecture_R1.H2 := by
  intro n S cut a ha
  -- The coordinate for a cut is its weight on one side and zero on the other.
  let F (u : Fin n) : lp (fun _ : ℕ => ℝ) 1 :=
    ⟨fun i => if i ∈ S ∧ cut i u = true then a i else 0,
      memℓp_gen (summable_of_ne_finset_zero (s := S) fun i hi => by simp [hi])⟩
  refine ⟨F, fun u v => ?_⟩
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, lp.coeFn_sub, Pi.sub_apply, F]
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    cases hu : cut i u <;> cases hv : cut i v <;> simp [hi, abs_of_nonneg (ha i hi)]
  · intro i hi
    simp [hi]
