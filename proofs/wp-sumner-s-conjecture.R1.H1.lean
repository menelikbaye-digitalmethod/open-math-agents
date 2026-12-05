import OMAReductions.R_wp_sumner_s_conjecture_R1

-- Step wp-sumner-s-conjecture.R1.H1: hypothesis H1 of reduction wp-sumner-s-conjecture.R1
-- Credit: @josusanmartin
-- A directed path is a special oriented tree, and every tournament on at least n vertices has a directed path on n vertices by the insertion argument behind Redei theorem.

open OMA.S_wp_sumner_s_conjecture

lemma oma_ins {V : Type} (T : V → V → Prop) (hT : ∀ x y, x ≠ y → (T x y ∨ T y x)) (a : V) :
    ∀ l : List V, l.IsChain T → a ∉ l →
      ∃ l' : List V, l'.Perm (a :: l) ∧ l'.IsChain T ∧ (l'.head? = some a ∨ l'.head? = l.head?) := by
  intro l
  induction l with
  | nil => intro _ _; exact ⟨[a], List.Perm.refl _, List.IsChain.singleton a, Or.inl rfl⟩
  | cons b t ih =>
    intro hc ha
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
    by_cases h : T a b
    · exact ⟨a :: b :: t, List.Perm.refl _, List.IsChain.cons_cons h hc, Or.inl rfl⟩
    · have hba : T b a := (hT a b hab).resolve_left h
      obtain ⟨hbt,hct⟩ := List.isChain_cons.mp hc
      obtain ⟨t', hp, hc', hh⟩ := ih hct (fun hm => ha (List.mem_cons_of_mem b hm))
      refine ⟨b :: t', ?_, ?_, Or.inr rfl⟩
      · exact (List.Perm.cons b hp).trans (List.Perm.swap a b t)
      · rw [List.isChain_cons]
        refine ⟨?_, hc'⟩
        intro y hy
        rcases hh with hh | hh
        · rw [hh] at hy
          simp at hy
          subst hy
          exact hba
        · rw [hh] at hy
          exact hbt y hy

lemma oma_path {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop)
    (hT : ∀ x y, x ≠ y → (T x y ∨ T y x)) :
    ∀ k, k ≤ Fintype.card V → ∃ l : List V, l.length = k ∧ l.Nodup ∧ l.IsChain T := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, List.nodup_nil, List.IsChain.nil⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hl, hn, hc⟩ := ih (by omega)
    have hex : ∃ a, a ∉ l := by
      by_contra hne
      push_neg at hne
      have hs : (Finset.univ : Finset V) ⊆ l.toFinset := fun x _ => List.mem_toFinset.mpr (hne x)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_univ, List.toFinset_card_of_nodup hn] at hcard
      omega
    obtain ⟨a, ha⟩ := hex
    obtain ⟨l', hp, hc', _⟩ := oma_ins T hT a l hc ha
    exact ⟨l', by rw [hp.length_eq]; simp [hl], hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, hn⟩), hc'⟩

theorem OMA.solution : OMA.R_wp_sumner_s_conjecture_R1.H1 := by
  intro n hn T hT O _ hg
  obtain ⟨g, hg⟩ := hg
  obtain ⟨l, hl, hnd, hc⟩ := oma_path T hT.2.1 n (by simp; omega)
  have hb (x : Fin n) : (g x : ℕ) < l.length := by simpa only [hl] using (g x).isLt
  refine ⟨fun x => l[(g x : ℕ)]'(hb x), ?_, ?_⟩
  · exact fun _ _ h => g.injective (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h))
  · intro x y hxy
    have e := (hg x y).mp hxy
    have h := hc.getElem (g x : ℕ) (e ▸ hb y)
    simpa only [← e] using h
