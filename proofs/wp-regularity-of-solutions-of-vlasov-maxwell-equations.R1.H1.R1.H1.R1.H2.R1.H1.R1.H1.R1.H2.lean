import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Set Filter Topology in
theorem OMA.solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro α _ V K T R Q₀ q hT hK hV h0 hex
  have hq : Continuous q := Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  clear_value q
  have hFc : Continuous (fun w : ℝ × α => q (V w.2 w.1)) := hq.comp hV
  have hzc : ∀ t, Continuous (fun z => q (V z t)) := fun t =>
    hFc.comp (Continuous.prodMk (continuous_const : Continuous fun _ : α => t) continuous_id)
  have htc : ∀ z, Continuous (fun t => q (V z t)) := fun z =>
    hFc.comp (Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : ℝ => z))
  obtain ⟨t0, ht0, z0, hz0, hR⟩ := hex
  have hne : K.Nonempty := ⟨z0, hz0⟩
  have hbdd : ∀ t, BddAbove ((fun z => q (V z t)) '' K) := fun t =>
    hK.bddAbove_image (hzc t).continuousOn
  have hle : ∀ t, ∀ z ∈ K, q (V z t) ≤ sSup ((fun z => q (V z t)) '' K) := fun t z hz =>
    le_csSup (hbdd t) ⟨z, hz, rfl⟩
  refine ⟨fun t => sSup ((fun z => q (V z t)) '' K), ?_,
    (hK.continuous_sSup (f := fun t z => q (V z t)) hFc).continuousOn,
    fun t _ z hz => hle t z hz, fun t _ => ?_, ?_⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact h0 z hz)
  · obtain ⟨z, hz, hzeq⟩ := (hK.image_of_continuousOn (hzc t).continuousOn).sSup_mem (hne.image _)
    exact ⟨z, hz, hzeq.symm⟩
  · rcases lt_or_eq_of_le ht0.2 with hlt | heq
    · exact ⟨t0, ⟨ht0.1, hlt⟩, hR.le.trans (hle t0 z0 hz0)⟩
    · subst heq
      have hev : ∀ᶠ s in 𝓝 t0, R < q (V z0 s) := (htc z0).continuousAt.eventually (lt_mem_nhds hR)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨max (t0 - ε / 2) (t0 / 2), ⟨?_, ?_⟩, ?_⟩
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact max_lt (by linarith) (by linarith)
      · have hd : dist (max (t0 - ε / 2) (t0 / 2)) t0 < ε := by
          rw [Real.dist_eq, abs_lt]
          constructor
          · have := le_max_left (t0 - ε / 2) (t0 / 2)
            linarith
          · have : max (t0 - ε / 2) (t0 / 2) < t0 := max_lt (by linarith) (by linarith)
            linarith
        exact (hball hd).le.trans (hle _ z0 hz0)
