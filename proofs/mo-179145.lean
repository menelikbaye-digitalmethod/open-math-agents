import OMAStatements.S_mo_179145

open OMA.S_mo_179145

theorem OMA.solution : type_of% @OMA.S_mo_179145.main := by
  intro V H; refine ⟨fun ⟨G, hG⟩ => ⟨fun E hE F hF => ((hG E).1 hE).2 F ((hG F).1 hF).1, fun S hS => ?_⟩, fun ⟨hinc, hcf⟩ => ?_⟩
  · obtain ⟨m, hSm, hm⟩ := zorn_subset_nonempty {T | Independent G T}
      (fun c hc hch _ => ⟨⋃₀ c, fun x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hxy =>
        (hch.total ha hb).elim (fun h => hc hb (h hxa) hyb hxy) (fun h => hc ha hxa (h hyb) hxy),
        fun _ => Set.subset_sUnion_of_mem⟩)
      S fun x hx y hy hxy => let ⟨E, hE, hxE, hyE⟩ := hS hx hy hxy; ((hG E).1 hE).1 hxE hyE hxy
    exact ⟨m, (hG m).2 ⟨hm.1, fun T hT hmT => hmT.antisymm (hm.2 hT hmT)⟩, hSm⟩
  · let G := SimpleGraph.fromRel fun x y => ¬ Cooccur H x y
    have key (S : Set V) : Independent G S ↔ Covered H S :=
      ⟨fun h x hx y hy hxy => by_contra fun hc => h hx hy hxy ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, .inl hc⟩),
       fun h x hx y hy hxy ha => ((SimpleGraph.fromRel_adj _ _ _).1 ha).2.elim (· (h hx hy hxy)) fun hc =>
         let ⟨E, hE, hxE, hyE⟩ := h hx hy hxy; hc ⟨E, hE, hyE, hxE⟩⟩
    have cov {E : Set V} (hE : E ∈ H) : Independent G E := (key E).2 fun _ hx _ hy _ => ⟨E, hE, hx, hy⟩
    refine ⟨G, fun S => ⟨fun hS => ⟨cov hS, fun T hT hST => ?_⟩, fun ⟨hS, hmax⟩ => ?_⟩⟩
    · obtain ⟨F, hF, hTF⟩ := hcf T ((key T).1 hT)
      exact hST.antisymm (hinc S hS F hF (hST.trans hTF) ▸ hTF)
    · obtain ⟨E, hE, hSE⟩ := hcf S ((key S).1 hS)
      exact hmax E (cov hE) hSE ▸ hE
