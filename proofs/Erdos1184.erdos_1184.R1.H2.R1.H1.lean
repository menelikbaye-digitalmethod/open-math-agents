import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

/-! Continuity transfers the uniform polynomial-range estimate to a fixed center. -/

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H1 := by
  intro F G hG hF α hα m hm
  have hb : 0 < 2 * m := by omega
  obtain ⟨M, hM⟩ := exists_nat_gt α
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff.mp (hG α hα))
    (1 / ((2 * m : ℕ) : ℝ)) (by positivity)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt
    (lt_min hδ (lt_min (sub_pos.mpr hα) (sub_pos.mpr hM)))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hF M (2 * m) hb)
  refine ⟨j + 1, max K 2, by omega, ?_⟩
  intro k hk n hn
  let x := Real.log (n : ℝ) / Real.log (k : ℝ)
  change |x - α| < 1 / ((j + 1 : ℕ) : ℝ) at hn
  rw [Nat.cast_add_one] at hn
  obtain ⟨hclose, hl, hu⟩ := (lt_min_iff.mp (hn.trans hj)).imp_right lt_min_iff.mp
  have hxlo : 1 < x := by linarith [(abs_lt.mp hl).1]
  have hxhi : x < (M : ℝ) := by linarith [(abs_lt.mp hu).2]
  have hk2 : 2 ≤ k := (le_max_right K 2).trans hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hkpos : 0 < (k : ℝ) := zero_lt_one.trans hk1
  have hlog := Real.log_pos hk1
  have hnpos : 0 < n := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    norm_num [x] at hxlo
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hkn : k < n := by
    have hh := (lt_div_iff₀ hlog).mp hxlo
    rw [one_mul] at hh
    exact_mod_cast (Real.log_lt_log_iff hkpos hnreal).mp hh
  have hpow : n ≤ k ^ M := by
    have hh := (div_lt_iff₀ hlog).mp hxhi
    rw [← Real.log_pow] at hh
    exact_mod_cast ((Real.log_lt_log_iff hnreal (pow_pos hkpos M)).mp hh).le
  have hfirst := hK k ((le_max_left K 2).trans hk) n hkn hpow
  have hsecond := hnear (show dist x α < δ by rwa [Real.dist_eq])
  rw [← Real.dist_eq] at hfirst ⊢
  refine (dist_triangle _ (G x) _).trans ((add_le_add hfirst hsecond.le).trans_eq ?_)
  push_cast
  field_simp
  <;> ring
