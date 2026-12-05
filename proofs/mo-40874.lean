import OMAStatements.S_mo_40874

open OMA.S_mo_40874

private theorem legal_cons {n : ℕ} (a s : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    legal a (s :: cs) ↔ s ⊆ a ∧ legal (a \ s) cs := by
  simp only [legal, List.forall_mem_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hs, hall⟩, hdis, hp⟩
    refine ⟨hs, ?_, hp⟩
    intro t ht x hx
    exact Finset.mem_sdiff.mpr ⟨hall t ht hx, fun hxs =>
      Finset.disjoint_left.mp (hdis t ht) hxs hx⟩
  · rintro ⟨hs, hall, hp⟩
    refine ⟨⟨hs, ?_⟩, ?_, hp⟩
    · intro t ht x hx
      exact (Finset.mem_sdiff.mp (hall t ht hx)).1
    · intro t ht
      exact Finset.disjoint_left.mpr fun x hxs hxt => (Finset.mem_sdiff.mp (hall t ht hxt)).2 hxs

private theorem optimum {n : ℕ} (pool : List (Finset (Fin n))) (a : Finset (Fin n)) :
    (∃ cs, cs.Sublist pool ∧ legal a cs ∧ cs.length = pack pool a) ∧
    ∀ cs, cs.Sublist pool → legal a cs → cs.length ≤ pack pool a := by
  induction pool generalizing a with
  | nil =>
    refine ⟨⟨[], .slnil, by simp [legal], rfl⟩, ?_⟩
    intro cs h _
    cases h
    rfl
  | cons s rest ih =>
    obtain ⟨⟨skip, hskip, lskip, nskip⟩, bskip⟩ := ih a
    obtain ⟨⟨take, htake, ltake, ntake⟩, btake⟩ := ih (a \ s)
    constructor
    · by_cases hs : s ⊆ a
      · by_cases hk : pack rest a ≤ pack rest (a \ s) + 1
        · exact ⟨s :: take, htake.cons_cons s, (legal_cons ..).mpr ⟨hs, ltake⟩,
            by simp [pack, hs, max_eq_right hk, ntake]⟩
        · exact ⟨skip, hskip.cons s, lskip, by simp [pack, hs, max_eq_left (le_of_not_ge hk), nskip]⟩
      · exact ⟨skip, hskip.cons s, lskip, by simp [pack, hs, nskip]⟩
    · intro cs h hleg
      cases h with
      | cons _ htail =>
        have hb := bskip _ htail hleg
        by_cases hs : s ⊆ a <;> simp [pack, hs] <;> omega
      | cons_cons _ htail =>
        obtain ⟨hs, hl⟩ := (legal_cons ..).mp hleg
        have hb := btake _ htail hl
        simp [pack, hs]
        omega

theorem OMA.solution : type_of% @OMA.S_mo_40874.main := by
  intro n G edgeCurve v target _
  exact optimum _ _
