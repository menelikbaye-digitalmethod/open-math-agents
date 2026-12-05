import OMAStatements.S_arxiv_2610_05068

/-! On the complete graph on `Fin 2` no backbite exists, so `[0, 1]` does not reach `[1, 0]`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_05068.main) := fun h => by
  rcases (h 2 ⊤ (by simp) [0, 1] [1, 0] ⟨by decide, rfl, by simp⟩
    ⟨by decide, rfl, by simp⟩).cases_head with h | ⟨_, ⟨u, hu, _, _, j, _, _, _, _⟩, _⟩
  · simp at h
  · have : u.length = 2 := by
      simp at hu
      rcases hu with rfl | rfl <;> rfl
    omega
