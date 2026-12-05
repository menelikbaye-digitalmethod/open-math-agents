import OMAStatements.S_mo_333438

open OMA.S_mo_333438

private theorem verify_iff {n : ℕ} (g : Fin n → Fin n → Bool) (w) :
    verify g w = true ↔ ∀ u v, crosses w u v = g u v := by
  simp [verify]

theorem OMA.solution : type_of% @OMA.S_mo_333438.main := by
  intro n g
  constructor
  · intro w hw
    exact ⟨List.mem_permutations.mp (List.mem_of_find?_eq_some hw),
      (verify_iff g w).mp (List.find?_some hw)⟩
  · simp only [recognize, List.find?_eq_none, List.mem_permutations, verify_iff, representation]
    grind
