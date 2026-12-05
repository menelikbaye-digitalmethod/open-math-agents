import OMAStatements.S_mo_194366


open OMA.S_mo_194366

private theorem wordsNodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
      rw [words, List.nodup_append']
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro w ha hb
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ha
      simp at hb

private theorem matchesTrue (r b : ℕ) (recent w : List Bool) (counts target : Counts) :
    fits r b recent counts target (true :: w) =
      if r = 0 then false else
        fits (r - 1) b (true :: recent.take 1) (advance recent true counts) target w := by
  cases r <;> simp [fits, consume]

private theorem matchesFalse (r b : ℕ) (recent w : List Bool) (counts target : Counts) :
    fits r b recent counts target (false :: w) =
      if b = 0 then false else
        fits r (b - 1) (false :: recent.take 1) (advance recent false counts) target w := by
  cases b <;> simp [fits, consume]

private theorem countWords (n r b : ℕ) (recent : List Bool) (counts target : Counts) :
    ((words n).filter (fits r b recent counts target)).length =
      ways target n r b recent counts := by
  induction n generalizing r b recent counts with
  | zero =>
      by_cases h : r = 0 ∧ b = 0 ∧ counts = target
      · simp [words, fits, consume, ways, h]
      · simp [words, fits, consume, ways, h]
        intro hr hb hc
        exact h ⟨hr.symm, hb.symm, hc⟩
  | succ n ih =>
      simp only [words, List.filter_append, List.length_append, List.filter_map, List.length_map,
        Function.comp_def, matchesTrue, matchesFalse, ways]
      by_cases hr : r = 0 <;> by_cases hb : b = 0 <;> simp [hr, hb, ih]

theorem OMA.solution : type_of% @OMA.S_mo_194366.main := by
  intro r b target
  unfold probability
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup ((wordsNodup _).filter _), countWords]
