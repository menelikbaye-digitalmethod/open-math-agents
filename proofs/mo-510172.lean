import OMAStatements.S_mo_510172
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_510172.main := by
  intro G _ _ _ _ _ _ _ _ _ _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rcases subsingleton_or_nontrivial G with h | h
  · have : Finite G := inferInstance
    infer_instance
  · obtain ⟨a, ha⟩ := exists_ne (0:G)
    have : NoMaxOrder G := ⟨fun x => by
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨x - a, lt_sub_iff_add_lt.2 (add_lt_of_neg_right _ h)⟩
      · exact ⟨x + a, lt_add_of_pos_right _ h⟩⟩
    have : NoMinOrder G := ⟨fun x => by
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨x + a, add_lt_of_neg_right _ h⟩
      · exact ⟨x - a, sub_lt_self _ h⟩⟩
    refine ⟨fun x n hn => ?_⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 hn
    obtain ⟨l', hl1, hl2⟩ := exists_between hl
    obtain ⟨u', hu1, hu2⟩ := exists_between hu
    exact ⟨Set.Icc l' u', Icc_mem_nhds hl2 hu1, fun y hy => hs ⟨lt_of_lt_of_le hl1 hy.1, lt_of_le_of_lt hy.2 hu2⟩, isCompact_Icc⟩
