import OMAStatements.S_mo_309390
import Mathlib
open Set Topology Filter OMA.S_mo_309390

theorem OMA.solution : type_of% @OMA.S_mo_309390.main := by
  intro X P _ _ _ _ _ _ d hd
  have charac (p : P) : p ∈ ideal d ↔ ∀ K : Set X, IsCompact K → p ∈ closure (d '' Kᶜ) := by
    change (_, p) ∈ closure _ ↔ _
    rw [mem_closure_iff_nhds]
    constructor
    · intro h K hK
      apply mem_closure_iff_nhds.mpr
      intro V hV
      have hc := (hK.image OnePoint.continuous_coe).isClosed
      have hi : OnePoint.infty ∈ (OnePoint.some '' K)ᶜ := by simp
      obtain ⟨_, ⟨⟨ha,hb⟩, x,rfl⟩⟩ := h _ (prod_mem_nhds (hc.isOpen_compl.mem_nhds hi) hV)
      exact ⟨d x,hb,x,by simpa using ha,rfl⟩
    · intro h U hU
      obtain ⟨A,hA,B,hB,hsub⟩ := mem_nhds_prod_iff.mp hU
      have hpre : OnePoint.some ⁻¹' A ∈ cocompact X := by
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact preimage_mem_comap hA
      obtain ⟨K,hK,hKA⟩ := mem_cocompact.mp hpre
      obtain ⟨_,hb,x,hx,rfl⟩ := mem_closure_iff_nhds.mp (h K hK) B hB
      exact ⟨(OnePoint.some x,d x),hsub ⟨hKA hx,hb⟩,x,rfl⟩
  refine ⟨isClosed_closure.isCompact,charac,?_⟩
  intro he
  ext p
  rw [charac, frontier, he.isOpen_range.interior_eq]
  constructor
  · intro h
    refine ⟨by simpa using h ∅ isCompact_empty,?_⟩
    rintro ⟨x,rfl⟩
    obtain ⟨K,hK,hc⟩ := exists_compact_mem_nhds x
    have hn := he.isOpenMap.image_mem_nhds hc
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,heq⟩ := mem_closure_iff_nhds.mp (h K hK) _ hn
    exact hz (he.injective heq ▸ hy)
  · rintro ⟨hp,hn⟩ K hK
    apply mem_closure_iff_nhds.mpr
    intro U hU
    have hout : p ∈ (d '' K)ᶜ := fun h => hn (image_subset_range _ _ h)
    obtain ⟨_,⟨hu,hout'⟩,x,rfl⟩ := mem_closure_iff_nhds.mp hp _ (inter_mem hU ((hK.image hd).isClosed.isOpen_compl.mem_nhds hout))
    exact ⟨_,hu,x,fun hx => hout' ⟨x,hx,rfl⟩,rfl⟩
