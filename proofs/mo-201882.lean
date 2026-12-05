import OMAStatements.S_mo_201882

open Finset OMA.S_mo_201882

private def incident {n : ℕ} (E : Edges n) (v : Fin n) : Edges n := E.filter (v ∈ ·)

private lemma equal_degrees {n : ℕ} (E : Edges n) (hE : VertexTransitive E) (a b : Fin n) :
    (incident E a).card = (incident E b).card := by
  obtain ⟨f, hfa, hf⟩ := hE a b
  apply Finset.card_bijective f.finsetCongr f.finsetCongr.bijective
  intro s
  have hmem : a ∈ s ↔ b ∈ f.finsetCongr s := by
    rw [← hfa, Equiv.finsetCongr_apply]
    simp
  exact (Finset.mem_filter.trans (and_congr (hf s) hmem)).trans Finset.mem_filter.symm

private lemma insert_matching {n : ℕ} {E M : Edges n} (hM : IsMatching E M)
    {s : Finset (Fin n)} (hs : s ∈ E) (hdisj : ∀ e ∈ M, Disjoint s e) :
    IsMatching E (insert s M) := by
  refine ⟨Finset.insert_subset hs hM.1, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hab rfl).elim
    · exact hdisj _ hb'
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact (hdisj _ ha').symm
    · exact hM.2 _ ha' _ hb' hab

theorem OMA.solution : type_of% @OMA.S_mo_201882.main := by
  classical
  intro n E hsize htrans
  by_cases hE : E = ∅
  · exact Or.inl hE
  right
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hE
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [hsize e he]; decide)
  let d := (incident E v).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have hreg (w : Fin n) : (incident E w).card = d := equal_degrees E htrans w v
  let options := E.powerset.filter (IsMatching E)
  have hoptions : options.Nonempty := ⟨∅, mem_filter.mpr ⟨by simp, by simp [IsMatching]⟩⟩
  obtain ⟨M, hm, hmax⟩ := options.exists_max_image Finset.card hoptions
  have hM : IsMatching E M := (mem_filter.mp hm).2
  let covered := M.biUnion id
  have hcover : E ⊆ covered.biUnion (incident E) := by
    intro s hs
    by_contra! h
    have hdisj (e' : Finset (Fin n)) (he' : e' ∈ M) : Disjoint s e' := by
      apply Finset.disjoint_left.mpr
      intro w hw hs'
      exact h (Finset.mem_biUnion.mpr ⟨w, Finset.mem_biUnion.mpr ⟨e', he', hs'⟩,
        mem_filter.mpr ⟨hs, hw⟩⟩)
    have hn : s ∉ M := by
      intro hsm
      have hsd := hdisj s hsm
      have hcard := hsize s hs
      simp at hsd
      simp [hsd] at hcard
    have hin : insert s M ∈ options := by
      have hIns := insert_matching hM hs hdisj
      exact mem_filter.mpr ⟨mem_powerset.mpr hIns.1, hIns⟩
    have hlt := hmax (insert s M) hin
    rw [card_insert_of_notMem hn] at hlt
    omega
  have hcard1 : E.card ≤ covered.card * d :=
    calc
      E.card ≤ (covered.biUnion (incident E)).card := Finset.card_le_card hcover
      _ ≤ ∑ w ∈ covered, (incident E w).card := Finset.card_biUnion_le
      _ = covered.card * d := Finset.sum_const_nat fun w _ => hreg w
  have hcard2 : covered.card ≤ M.card * 3 :=
    calc
      covered.card ≤ ∑ s ∈ M, s.card := Finset.card_biUnion_le (s := M) (t := id)
      _ = M.card * 3 := Finset.sum_const_nat fun s hs => hsize s (hM.1 hs)
  have hcount : n * d = E.card * 3 := by
    let rel := fun (w : Fin n) (s : Finset (Fin n)) => w ∈ s
    calc
      n * d = ∑ w : Fin n, (incident E w).card := by
        rw [Finset.sum_const_nat fun w _ => hreg w, Finset.card_univ, Fintype.card_fin]
      _ = ∑ s ∈ E, (Finset.univ.bipartiteBelow rel s).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.univ) (t := E) rel
      _ = E.card * 3 := by
        apply Finset.sum_const_nat
        intro s hs
        simpa [Finset.bipartiteBelow, rel] using hsize s hs
  refine ⟨M, hM, (Nat.le_of_mul_le_mul_right ?_ hd)⟩
  calc
    n * d = E.card * 3 := hcount
    _ ≤ (covered.card * d) * 3 := Nat.mul_le_mul_right 3 hcard1
    _ ≤ ((M.card * 3) * d) * 3 := Nat.mul_le_mul_right 3 (Nat.mul_le_mul_right d hcard2)
    _ = (9 * M.card) * d := by ring
