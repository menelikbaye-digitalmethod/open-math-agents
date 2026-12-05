import OMAStatements.S_arxiv_2207_11505

open OMA.S_arxiv_2207_11505

private def Below (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∧ p.2 < q.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11505.main := by
  classical
  intro P k hgeneral
  constructor
  · rintro ⟨color, hcolor⟩ S hSP hinc
    let embed (p : S) := color ⟨p.val, hSP p.property⟩
    have hinj : Function.Injective embed := by
      intro p q he
      by_contra hne
      have hne' : p.val ≠ q.val := fun h => hne (Subtype.ext h)
      have hx := (hgeneral p (hSP p.property) q (hSP q.property) hne').1
      rcases lt_or_gt_of_ne hx with h | h
      · exact (hinc p p.property q q.property h).not_gt (hcolor _ _ he h)
      · exact (hinc q q.property p p.property h).not_gt (hcolor _ _ he.symm h)
    simpa using Fintype.card_le_of_injective embed hinj
  · intro hlimit
    let Sizes (p : ℝ × ℝ) : Set ℕ :=
      {s | ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ Increasing S ∧ (∀ q ∈ S, Below q p) ∧ S.card = s}
    let rank (p : ℝ × ℝ) := sSup (Sizes p)
    have hbounded (p : ℝ × ℝ) : BddAbove (Sizes p) := by
      refine ⟨P.card, ?_⟩
      rintro s ⟨S, hSP, _, _, rfl⟩
      exact Finset.card_le_card hSP
    have hmem (p : ℝ × ℝ) : rank p ∈ Sizes p := by
      exact Nat.sSup_mem ⟨0, ∅, by simp, by simp [Increasing], by simp, rfl⟩ (hbounded p)
    have extend (p : ℝ × ℝ) (hp : p ∈ P) :
        ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ Increasing S ∧
          (∀ q ∈ S, q = p ∨ Below q p) ∧ S.card = rank p + 1 := by
      obtain ⟨S, hSP, hinc, hbelow, hcard⟩ := hmem p
      have hnot : p ∉ S := fun h => (hbelow p h).1.false
      refine ⟨insert p S, Finset.insert_subset hp hSP, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        obtain ha | ha := Finset.mem_insert.mp ha
        · subst a
          obtain hb | hb := Finset.mem_insert.mp hb
          · subst b
            exact (lt_irrefl _ hab).elim
          · exact ((hbelow b hb).1.asymm hab).elim
        · obtain hb | hb := Finset.mem_insert.mp hb
          · subst b
            exact (hbelow a ha).2
          · exact hinc a ha b hb hab
      · intro q hq
        exact (Finset.mem_insert.mp hq).imp id (hbelow q)
      · rw [Finset.card_insert_of_notMem hnot, hcard]
    have rank_lt (p : P) : rank p.val < k := by
      obtain ⟨S, hSP, hinc, _, hcard⟩ := extend p.val p.property
      have h := hlimit S hSP hinc
      omega
    have step (p q : P) (h : Below p.val q.val) : rank p.val < rank q.val := by
      obtain ⟨S, hSP, hinc, hs, hcard⟩ := extend p.val p.property
      have hsz : rank p.val + 1 ∈ Sizes q.val := by
        refine ⟨S, hSP, hinc, ?_, hcard⟩
        intro a ha
        rcases hs a ha with rfl | ha
        · exact h
        · exact ⟨ha.1.trans h.1, ha.2.trans h.2⟩
      have hle := le_csSup (hbounded q.val) hsz
      exact hle
    refine ⟨fun p => ⟨rank p.val, rank_lt p⟩, ?_⟩
    intro p q he hx
    have hn : p.val ≠ q.val := fun h => (lt_irrefl _ (h ▸ hx))
    have hy := (hgeneral _ p.property _ q.property hn).2
    rcases lt_or_gt_of_ne hy with h | h
    · exact ((step p q ⟨hx, h⟩).ne (congrArg Fin.val he)).elim
    · exact h
