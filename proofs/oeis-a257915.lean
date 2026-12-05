import OMAStatements.S_oeis_a257915

-- a(1) = 2, d(1) = 0: every step keeps a at least 2 (Step 1 stops at 2, Step 2 goes up), so 1 is never hit.
open OMA.S_oeis_a257915 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257915.main) := fun h => by
  obtain ⟨n, hn⟩ := (h 2 0).1.2.ge Int.one_pos
  have : ∀ n, 2 ≤ (orbit 2 0 n).a := fun n => n.rec le_rfl fun _ _ => by
    simp only [orbit, step]; unfold Option.getD; repeat' split
    all_goals first | omega | obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some ‹_›); simp at hi; omega
  linarith [this n]
