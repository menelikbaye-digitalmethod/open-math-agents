import OMAStatements.S_oeis_a243485

open OMA.S_oeis_a243485 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243485.main := by
  intro g n h e
  obtain ⟨p, q, hp, hq, rfl⟩ := g n h e
  have k : ∀ p q, p.Prime → q.Prime → p ≤ q → 0 < a (p + q) := fun p q hp hq l =>
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, by simp; have := hp.pos; omega, by simp [hp, hq, hp.pos, hq.pos]⟩
  rcases le_total p q with l | l
  · exact k p q hp hq l
  · rw [add_comm]; exact k q p hq hp l
