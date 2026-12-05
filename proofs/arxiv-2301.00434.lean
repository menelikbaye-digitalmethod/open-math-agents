import OMAStatements.S_arxiv_2301_00434

-- Cops: one on each vertex of S plus one on each vertex of S'. A robber off S sits next to a
-- vertex of S' holding two cops, and one pebbling step from there captures it in one turn.
open OMA.S_arxiv_2301_00434 Finset Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_00434.main := fun V _ G _ _ =>
  have H (S S' : Finset V) (h : S' ⊆ S) (c : ∀ r ∉ S, ∃ u ∈ S', G.Adj u r) : CanWinWithAtMost G (#S + #S') :=
    ⟨fun v => (if v ∈ S then 1 else 0) + if v ∈ S' then 1 else 0, by simp [sum_add_distrib], fun r => ⟨1, if hr : r ∈ S then .inl (by simp [hr]) else
      have ⟨u, hu, ha⟩ := c r hr
      .inr ⟨_, ⟨fun x y => if x = u ∧ y = r then 1 else 0, ⟨u, r, by simp⟩, by aesop, fun x => by by_cases x = u <;> simp_all [h hu], fun _ => rfl⟩, .inl (by simp [hr])⟩⟩⟩
  ⟨fun S S' _ => H S S', fun S hS => by simpa [two_mul] using H S S subset_rfl hS⟩
