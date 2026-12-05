import OMAStatements.S_mo_232149

open OMA.S_mo_232149

theorem OMA.solution : type_of% @OMA.S_mo_232149.main := by
  classical
  intro V G S p q hp hq hpq
  constructor
  · rintro ⟨f, g, hf, hg, hedge⟩
    have hfS (x : V) (hx : x ∈ S) : f x ∈ S := by
      have hne : f x ≠ g x := by
        intro he
        have h := (hedge x (p x)).mpr ⟨hx, Or.inl rfl⟩
        simpa [differenceEdges, he] using h
      obtain ⟨_, h | h⟩ := (hedge x (f x)).mp (Or.inl ⟨rfl, Ne.symm hne⟩)
      · exact h ▸ (hp.2.1 x hx).1
      · exact h ▸ (hq.2.1 x hx).1
    have hfc (x : V) (hx : x ∉ S) : f x ∉ S := by
      intro h
      exact hx (hf.1 x ▸ hfS (f x) h)
    let r := fun x ↦ if x ∈ S then x else f x
    refine ⟨r, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ S
      · simp [r, hx]
      · simp [r, hx, hfc x hx, hf.1 x]
    · intro x hx
      change x ∉ S at hx
      simpa [r, hx] using And.intro (hfc x hx) (hf.2.1 x (Set.mem_univ x)).2
    · intro x hx
      have hx' : x ∈ S := by simpa using hx
      simp [r, hx']
  · rintro ⟨r, hr⟩
    let join := fun (a : V → V) x ↦ if x ∈ S then a x else r x
    have hj (a : V → V) (ha : MatchingOn G S a) : MatchingOn G Set.univ (join a) := by
      refine ⟨?_, ?_, by simp⟩
      · intro x
        by_cases hx : x ∈ S
        · simp [join, hx, (ha.2.1 x hx).1, ha.1 x]
        · have hxr : r x ∉ S := (hr.2.1 x hx).1
          simp [join, hx, hxr, hr.1 x]
      · intro x _
        refine ⟨Set.mem_univ _, ?_⟩
        by_cases hx : x ∈ S
        · simpa [join, hx] using (ha.2.1 x hx).2
        · simpa [join, hx] using (hr.2.1 x hx).2
    refine ⟨join p, join q, hj p hp, hj q hq, ?_⟩
    intro x y
    by_cases hx : x ∈ S
    · simp only [differenceEdges, alternatingEdges, join, if_pos hx, hx, true_and]
      have hn := hpq x hx
      aesop
    · simp [differenceEdges, alternatingEdges, join, hx]
