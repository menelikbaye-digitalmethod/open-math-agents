import OMAStatements.S_arxiv_2212_06248

-- Credit: @Oceanswave
/-! Direct proof of `arxiv-2212.06248`: translation invariance of lattice–unit-cube intersections across cosets. -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06248.main := by
  intro n L
  refine ⟨⟨fun h y x => ?_, fun h x => ?_⟩, ⟨fun h y => ?_, fun h y x => ?_⟩⟩
  · obtain ⟨u, hu, hm⟩ := h (x - y); exact ⟨u, hu, by rwa [show x + u - y = x - y + u by abel]⟩
  · obtain ⟨u, hu, hm⟩ := h 0 x; exact ⟨u, hu, by rwa [sub_zero] at hm⟩
  · obtain ⟨u, hu, hm⟩ := h y 0; exact ⟨u, hu, by rwa [zero_add] at hm⟩
  · obtain ⟨u, hu, hm⟩ := h (y - x); exact ⟨u, hu, by rwa [show x + u - y = u - (y - x) by abel]⟩
