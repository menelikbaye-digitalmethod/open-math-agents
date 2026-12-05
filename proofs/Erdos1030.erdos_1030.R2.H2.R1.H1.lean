import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1

/- Same statement as a step proved earlier (lib: almostmono). -/

open Filter

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1.H1 := by
  intro u hu0 hu
  obtain ⟨K₁, hK₁⟩ := hu 1 one_pos
  have hbb : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun k => hu0 k⟩
  have hba : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨u K₁ + 1, eventually_map.mpr (eventually_atTop.mpr ⟨K₁, fun m hm => hK₁ K₁ m le_rfl hm⟩)⟩
  refine ⟨liminf u atTop, tendsto_order.2 ⟨fun a ha => eventually_lt_of_lt_liminf ha hbb, ?_⟩⟩
  intro a ha
  set L := liminf u atTop
  obtain ⟨K, hK⟩ := hu ((a - L) / 3) (by linarith)
  obtain ⟨k, hkK, hk⟩ := frequently_atTop.mp
    (frequently_lt_of_liminf_lt (b := L + (a-L)/3) hba.isCoboundedUnder_flip (by linarith)) K
  exact eventually_atTop.mpr ⟨k, fun m hm => by linarith [hK k m hkK hm]⟩
