import OMAStatements.S_mo_285808

open OMA.S_mo_285808



theorem OMA.solution : type_of% @OMA.S_mo_285808.main := by
  intro V X _ G f w hmin
  constructor
  · constructor
    · rintro ⟨he, hn⟩ v u hv h
      obtain ⟨k, hk⟩ := he u
      rw [← hn u k hk]
      exact hn v (k+1) (.step hv h hk)
    · intro hd
      constructor
      · intro v
        induction h : G.dist v w using Nat.strong_induction_on generalizing v with
        | h n ih =>
          by_cases hv : v = w
          · subst v; exact ⟨0, .stop⟩
          · obtain ⟨u, hu⟩ := hmin v hv
            have hh := hd v u hv hu
            obtain ⟨k, hk⟩ := ih (G.dist u w) (by omega) u rfl
            exact ⟨k+1, .step hv hu hk⟩
      · intro v k hk
        induction hk with
        | stop => simp
        | step hv h _ ih => rw [ih]; exact hd _ _ hv h
  · rintro h ⟨bound, hb⟩
    obtain ⟨v,u,hadj,hlt⟩ := h (bound 1)
    have hle := hb v u
    rw [G.dist_eq_one_iff_adj.mpr hadj] at hle
    exact (not_lt_of_ge hle) hlt
