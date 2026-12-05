import OMAStatements.S_mo_275697

-- Idea: X = E * Y * E = C * Cᵀ with E = diagonal x, so the first part is charpoly_mul_comm
-- and the second part is C * Cᵀ = V S Wᵀ W S Vᵀ = V S^2 Vᵀ; simp does the reassociation.
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_275697.main := by
  intro n Y U x l _ _ hl hY C X
  have h : X = C * Cᵀ := by
    trans diagonal x * Y * diagonal x
    ext; simp [X, hadamard]; ring
    simp [C, hY, mul_assoc, ← mul_assoc (diagonal _) (diagonal _), (hl _).le]
  exact ⟨h ▸ charpoly_mul_comm .., fun V W s _ hW _ hC => by
    simp [h, hC, mul_assoc, ← mul_assoc Wᵀ, hW, ← mul_assoc (diagonal s), sq]⟩
