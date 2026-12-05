import OMAStatements.S_mo_461340
import Mathlib

open Finset OMA.S_mo_461340

theorem OMA.solution : type_of% @OMA.S_mo_461340.main := by
  classical
  intro n k
  let ext (u : Finset (Cell n)) := (univ.powersetCard k).filter (u ⊆ ·)
  have hm {s t : Finset (Cell n)} (hst : s ⊆ t) : crosses s → crosses t := by
    rintro ⟨a, ha, b, hb, h0, hn, hp⟩
    refine ⟨a, hst ha, b, hst hb, h0, hn, hp.mono ?_⟩
    rintro _ _ ⟨hu, hv, h1⟩; exact ⟨hst hu, hst hv, h1⟩
  have hall : arrangements n k = (minimalCrossings n).biUnion ext := by
    ext s; simp only [arrangements, ext, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hk, hs⟩
      obtain ⟨t, ht, hmin⟩ := (s.powerset.filter crosses).exists_min_image card ⟨s, by simp [hs]⟩
      obtain ⟨hts, htc⟩ := mem_filter.1 ht
      exact ⟨t, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), htc, fun u hut huc =>
        not_lt_of_ge (hmin u (mem_filter.2 ⟨mem_powerset.2 (hut.subset.trans (mem_powerset.1 hts)), huc⟩)) (card_lt_card hut)⟩,
        hk, mem_powerset.1 hts⟩
    · rintro ⟨t, ht, hk, hts⟩
      exact ⟨hk, hm hts (mem_filter.1 ht).2.1⟩
  rw [hall, inclusion_exclusion_card_biUnion]
  conv_rhs => rw [← sum_attach, attach_eq_univ]
  refine sum_congr rfl fun f _ => ?_
  have hne := (mem_filter.1 f.2).2
  have hi : f.1.inf' hne ext = ext (f.1.biUnion id) := by
    ext s; rw [Finset.mem_inf']; obtain ⟨u, hu⟩ := hne
    simp only [ext, mem_filter, biUnion_subset, id_eq]
    exact ⟨fun h => ⟨(h u hu).1, fun v hv => (h v hv).2⟩, fun ⟨h1, h2⟩ v hv => ⟨h1, h2 v hv⟩⟩
  rw [hi]; congr 1; simp only [Nat.cast_inj, ext, completions]
  split_ifs with h
  · simpa using card_filter_powersetCard_subset _ _ _ (subset_univ _) h
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs hsub => h ((mem_powersetCard.1 hs).2 ▸ card_le_card hsub))
