import FormalConjectures.OptimizationConstants.«7a»

/-! Shortens the neighborhood separation argument from PR #124556 (Apache-2.0).
Earlier proofs: DasPechCodeWeg, GuillaumeBAUD-coder, konradsiebor, jacklarmer.
The two rational-cast goals are discharged together. -/

open Filter

theorem OMA.solution : type_of% @Constant7a.two_le_irrationalityExponent := by
  intro x hx
  refine le_sSup ⟨2, ?_, rfl⟩
  refine ⟨1, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨ε, hε, hs⟩ := (hx.eventually_forall_le_dist_cast_rat_of_den_le N).exists_gt
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt x hε
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hx r
  refine ⟨q.den, le_of_not_ge fun h => ?_, q.num, ?_⟩
  · exact (hs q h).not_gt (hqr.trans (by simpa [Real.dist_eq] using hr))
  · simpa [← Rat.cast_def] using And.intro (hx.ne_rat q) hq
