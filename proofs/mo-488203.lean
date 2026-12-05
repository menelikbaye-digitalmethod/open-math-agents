import OMAStatements.S_mo_488203

open Filter Topology
open scoped Classical

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488203.main) := by
  intro h
  let s (n : ℕ) : ℝ := 1 / (n + 1)
  let g (x : ℝ) : ℝ := if x ∈ Set.range s then 1 else 0
  have p n : 0 < s n := by positivity
  have t : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM, -⟩ := h 0 s (fun n x => if |x| < s n then 0 else g x) g (fun _ => 0) t
    (fun n => (p n).ne')
    (fun x hx => tendsto_const_nhds.congr' ((t.eventually (gt_mem_nhds (abs_pos.2 hx))).mono
      fun n hn => by simp [not_lt.2 hn.le]))
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun n x hx => by
      have : x ∉ Set.range s := fun h' => hx (Or.inr h')
      simpa only [g, if_neg this, ite_self, dist_self] using hε)
    (fun n => tendsto_const_nhds.congr' (nhdsWithin_le_nhds
      (((continuous_abs.tendsto' 0 0 abs_zero).eventually (gt_mem_nhds (p n))).mono
        fun x hx => by simp [hx])))
  have e1 := tendsto_nhds_unique ((hM.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ t (.of_forall fun n => (p n).ne'))).congr fun n => if_pos ⟨n, rfl⟩) tendsto_const_nhds
  have e2 := tendsto_nhds_unique ((hM.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ (by simpa using t.neg) (.of_forall fun n => (neg_neg_of_pos (p n)).ne))).congr
      fun n => if_neg fun ⟨k, hk⟩ => by linarith [p k, p n]) tendsto_const_nhds
  linarith
