import OMAStatements.S_mo_222135

open OMA.S_mo_222135

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222135.main) := by
  intro h
  let E : Finset (Fin 6 × Fin 4) := Finset.univ.filter fun (l, r) =>
    r.val = l.val % 3 ∨ (3 ≤ l.val ∧ r.val = 3)
  have expands : KNbhd 6 4 3 E := by
    unfold KNbhd
    decide +kernel
  have bound : minEdges 6 4 3 ≤ 9 := by
    unfold minEdges
    exact Nat.sInf_le ⟨E, expands, by decide⟩
  rw [h 6 4 3 (by decide) (by decide) (by decide) (by decide)] at bound
  exact (by decide : ¬ 10 ≤ 9) bound
