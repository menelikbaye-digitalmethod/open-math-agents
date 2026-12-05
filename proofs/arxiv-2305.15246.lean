import OMAStatements.S_arxiv_2305_15246

-- Problem: arxiv-2305.15246 (statement written in this run, statements/arxiv-2305.15246.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_15246.main := by
  intro f _ y
  apply le_antisymm
  · let I : {I : Set ℝ // I.OrdConnected ∧ y ∈ I} :=
      ⟨{y}, Set.ordConnected_singleton, Set.mem_singleton y⟩
    calc
      (f y : EReal) ≤ ⨅ x : I.1, (f x : EReal) := by
        apply le_iInf
        intro x
        have hx : (x : ℝ) = y := Set.mem_singleton_iff.mp x.property
        rw [hx]
      _ ≤ _ := le_iSup (fun J : {I : Set ℝ // I.OrdConnected ∧ y ∈ I} =>
        ⨅ x : J.1, (f x : EReal)) I
  · apply iSup_le
    intro I
    exact iInf_le (fun x : I.1 => (f x : EReal)) ⟨y, I.2.2⟩
