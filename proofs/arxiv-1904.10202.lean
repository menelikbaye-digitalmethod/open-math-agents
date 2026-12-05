import OMAStatements.S_arxiv_1904_10202

open List Finset OMA.S_arxiv_1904_10202

private theorem mem_palFactors {A : Type} [DecidableEq A] {w p : List A} :
    p ∈ palFactors w ↔ p <:+: w ∧ p.reverse = p := by
  classical
  unfold palFactors
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_sublists]
  exact and_iff_right_of_imp (fun h => h.1.sublist)

private theorem factor_earlier {A : Type} {l p r w : List A} {a : A}
    (hn : r ≠ []) (h : l ++ p ++ r = w ++ [a]) : p <:+: w := by
  rcases eq_nil_or_concat' r with he | ⟨r', b, rfl⟩
  · exact (hn he).elim
  · have hh : (l ++ p ++ r') ++ [b] = w ++ [a] := by
      simpa only [append_assoc] using h
    exact ⟨l, r', by simpa using congrArg List.dropLast hh⟩

private theorem factor_old_or_suffix {A : Type} {p w : List A} {a : A}
    (hf : p <:+: w ++ [a]) : p <:+: w ∨ p <:+ w ++ [a] := by
  obtain ⟨l, r, hr⟩ := hf
  by_cases he : r = []
  · exact Or.inr ⟨l, by simpa [he] using hr⟩
  · exact Or.inl (factor_earlier he hr)

private theorem earlier_of_nested {A : Type} {p q w : List A} {a : A}
    (hp : p.reverse = p) (hq : q.reverse = q) (hpq : p <:+ q)
    (hne : p ≠ q) (hw : q <:+ w ++ [a]) : p <:+: w := by
  have pre : p <+: q := by simpa only [hp, hq] using List.reverse_prefix.mpr hpq
  obtain ⟨r, rfl⟩ := pre
  obtain ⟨l, hl⟩ := hw
  have hr : r ≠ [] := by rintro rfl; simp at hne
  exact factor_earlier hr (by simpa only [append_assoc] using hl)

private theorem unique_new {A : Type} {p q w : List A} {a : A}
    (hp : p <:+ w ++ [a]) (hq : q <:+ w ++ [a]) (hpp : p.reverse = p)
    (hqq : q.reverse = q) (hpold : ¬ p <:+: w) (hqold : ¬ q <:+: w) : p = q := by
  by_contra hne
  rcases suffix_or_suffix_of_suffix hp hq with h | h
  · exact hpold (earlier_of_nested hpp hqq h hne hq)
  · exact hqold (earlier_of_nested hqq hpp h (fun h => hne h.symm) hp)

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10202.main := by
  intro A _ w
  classical
  induction w using List.reverseRecOn with
  | nil =>
    have hF : palFactors ([] : List A) = {[]} := by
      ext p
      simp [mem_palFactors]
      rintro rfl; rfl
    rw [hF, card_singleton]
    refine ⟨by simp, ⟨?_, fun _ => by simp⟩⟩
    intro _ v hv hn
    exact (hn (hv.eq_of_length_le (by simp))).elim
  | append_singleton w a ih =>
    have prefixSplit :
        (∀ v : List A, v <+: w ++ [a] → v ≠ [] → HasUniquePalSuffix v) ↔
        (∀ v : List A, v <+: w → v ≠ [] → HasUniquePalSuffix v) ∧
          HasUniquePalSuffix (w ++ [a]) := by
      constructor
      · intro h
        exact ⟨fun v hv => h v (prefix_append_of_prefix hv),
          h _ (by simp) (by simp)⟩
      · rintro ⟨h, hlast⟩ v hv hn
        by_cases hl : v.length ≤ w.length
        · exact h v (prefix_of_prefix_length_le hv (prefix_append w [a]) hl) hn
        · have he : v = w ++ [a] := hv.eq_of_length_le (by simp; omega)
          exact he ▸ hlast
    have old : palFactors w ⊆ palFactors (w ++ [a]) := by
      intro p hp
      obtain ⟨hf, hr⟩ := mem_palFactors.mp hp
      exact mem_palFactors.mpr ⟨hf.trans (infix_append_left), hr⟩
    rw [prefixSplit, ← ih.2]
    by_cases hnew : HasUniquePalSuffix (w ++ [a])
    · obtain ⟨q, hq, hqr, hqn⟩ := hnew
      have hqn : ¬ q <:+: w := by simpa using hqn
      have hF : palFactors (w ++ [a]) = insert q (palFactors w) := by
        ext p
        constructor
        · intro hp
          obtain ⟨hf, hr⟩ := mem_palFactors.mp hp
          by_cases hpold : p <:+: w
          · exact mem_insert_of_mem (mem_palFactors.mpr ⟨hpold, hr⟩)
          · have hps := (factor_old_or_suffix hf).resolve_left hpold
            exact mem_insert.mpr (Or.inl (unique_new hps hq hr hqr hpold hqn))
        · intro hp
          rcases mem_insert.mp hp with rfl | hp
          · exact mem_palFactors.mpr ⟨hq.isInfix, hqr⟩
          · exact old hp
      have hExists : HasUniquePalSuffix (w ++ [a]) := ⟨q, hq, hqr, by simpa using hqn⟩
      rw [hF, card_insert_of_notMem (fun h => hqn (mem_palFactors.mp h).1)]
      simp only [length_append, length_singleton, hExists, and_true]
      omega
    · have hF : palFactors (w ++ [a]) = palFactors w := by
        apply Subset.antisymm _ old
        intro p hp
        obtain ⟨hf, hr⟩ := mem_palFactors.mp hp
        by_cases hpold : p <:+: w
        · exact mem_palFactors.mpr ⟨hpold, hr⟩
        · exact (hnew ⟨p, (factor_old_or_suffix hf).resolve_left hpold, hr,
            by simpa using hpold⟩).elim
      rw [hF]
      simp only [length_append, length_singleton, hnew, and_false, iff_false]
      omega
