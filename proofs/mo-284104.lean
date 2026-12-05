import OMAStatements.S_mo_284104

open OMA.S_mo_284104

theorem OMA.solution : type_of% @OMA.S_mo_284104.main := by
  intro A _ _ s t π hfix hspecial
  let D := Algebra.adjoin ℂ (s ∩ t)
  have fixed : Algebra.adjoin ℂ s ≤ π.equalizer (AlgHom.id ℂ A) :=
    Algebra.adjoin_le (fun x hx => hfix x hx)
  have specialize : Algebra.adjoin ℂ t ≤ D.comap π := by
    apply Algebra.adjoin_le
    intro x hx
    change π x ∈ D
    by_cases hs : x ∈ s
    · rw [hfix x hs]
      exact Algebra.subset_adjoin ⟨hs, hx⟩
    · obtain ⟨c, hc⟩ := hspecial x ⟨hx, hs⟩
      rw [hc]
      exact D.algebraMap_mem c
  apply le_antisymm
  · intro x hx
    have h : π x = x := fixed hx.1
    exact h ▸ specialize hx.2
  · exact le_inf (Algebra.adjoin_mono Set.inter_subset_left)
      (Algebra.adjoin_mono Set.inter_subset_right)

