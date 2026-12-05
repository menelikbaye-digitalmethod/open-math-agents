import OMAReductions.R_mo_179790_R1

theorem OMA.solution : OMA.R_mo_179790_R1.H1 := by
  intro P Q _ _ hP hQ f
  obtain ⟨m, hm⟩ := zorn_le₀ {x : P × Q | x ≤ f x} fun c hc hChain => by
    obtain ⟨p, hp⟩ := hP _ (hChain.image (OrderHom.fst : P × Q →o P))
    obtain ⟨q, hq⟩ := hQ _ (hChain.image (OrderHom.snd : P × Q →o Q))
    have hs : IsLUB c (p, q) := isLUB_prod.mpr ⟨hp, hq⟩
    exact ⟨(p, q), hs.2 fun x hx => (hc hx).trans (f.monotone (hs.1 hx)), hs.1⟩
  exact ⟨m, (hm.eq_of_le (f.monotone hm.prop) hm.prop).symm⟩
