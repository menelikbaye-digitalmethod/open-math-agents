import OMAStatements.S_mo_428478


open Set Matroid OMA.S_mo_428478

theorem OMA.solution : type_of% @OMA.S_mo_428478.main := by
  classical
  intro V _ C hC M hM
  have hground : M✶.E = univ := by simpa using hM
  have hspan (s : Set V) : M✶.Spanning s ↔ M.Indep sᶜ := by
    rw [M✶.spanning_iff_compl_coindep (by simp [hM]), hground, ← compl_eq_univ_sdiff,
      dual_coindep_iff]
  have hdual :
      (∀ s, s ∈ AlexanderDual C ↔ M.Indep s) ↔
        (∀ s, s ∈ C ↔ ¬ M✶.Spanning s) := by
    constructor
    · intro h s
      have hs := h sᶜ
      change (sᶜ)ᶜ ∉ C ↔ M.Indep sᶜ at hs
      rw [compl_compl, ← hspan] at hs
      have hn := not_congr hs
      simpa only [not_not] using hn
    · intro h s
      change sᶜ ∉ C ↔ M.Indep s
      rw [h, hspan, compl_compl, not_not]
  rw [hdual]
  constructor
  · intro h s
    simp only [Facet, Hyperplane, h, hground, subset_univ, true_and]
  · intro h s
    constructor
    · intro hs hsp
      obtain ⟨t, hst, ht⟩ := (Set.toFinite C).exists_le_maximal hs
      exact ((h t).mp ht).1.2 (hsp.superset hst (by simp [hM]))
    · intro hs
      let D : Set (Set V) := {t | t ⊆ M✶.E ∧ ¬ M✶.Spanning t}
      have hsD : s ∈ D := ⟨by simp [hM], hs⟩
      obtain ⟨t, hst, ht⟩ := (Set.toFinite D).exists_le_maximal hsD
      exact hC ((h t).mpr ht).1 hst
