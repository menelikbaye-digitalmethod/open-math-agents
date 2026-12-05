import OMAStatements.S_oeis_a242585

-- n = 0: squareTriangular 0 = nth _ 0 = 1 (the least square triangular number), and tau 1 = 1 is not a multiple of 9.
open OMA.S_oeis_a242585 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242585.main) := fun h => by
  have e : sInf (Set.ofPred isSquareTriangular) = 1 :=
    le_antisymm (Nat.sInf_le ⟨le_rfl, 1, 1, rfl, rfl⟩) (le_csInf ⟨1, le_rfl, 1, 1, rfl, rfl⟩ fun k h => h.1)
  have := h 0 (by omega) (by omega)
  rw [a242585, squareTriangular, Nat.zero_sub, Nat.nth_zero, e] at this
  revert this; decide
