import OMAStatements.S_mo_68486

open OMA.S_mo_68486

theorem OMA.solution : type_of% @OMA.S_mo_68486.main := by
  intro b base k
  induction k with
  | zero =>
    intro ps
    by_cases h : base.Pairwise compatible <;> simp [search, h, rows, List.length_eq_zero_iff] <;> aesop
  | succ k ih =>
    intro ps
    have append_rows (qs : List (Perm b)) (p : Perm b) :
        rows base (qs ++ [p]) = rows base qs ++ block base p := by
      simp [rows, List.append_assoc]
    constructor
    · intro h
      obtain ⟨qs, hqs, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlen, hprev⟩ := (ih qs).mp hqs
      obtain ⟨hblock, hcross⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨by simp [hlen], by rw [append_rows, List.pairwise_append]; exact ⟨hprev, hblock, hcross⟩⟩
    · rintro ⟨hlen, hvalid⟩
      induction ps using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton qs p _ =>
        rw [append_rows, List.pairwise_append] at hvalid
        apply Finset.mem_biUnion.mpr
        refine ⟨qs, (ih qs).mpr ⟨by simpa using hlen, hvalid.1⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid.2⟩, rfl⟩
