import OMAStatements.S_oeis_a364906

open OMA.S_oeis_a364906

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a364906.main) := fun h => by
  have : a 1547 = 1 := by
    rw [a, show primeIndices 1547 = [4, 6, 7] by decide +kernel, Nat.card_eq_one_iff_exists]
    refine ⟨⟨fun _ => 1, by decide⟩, fun ⟨c, hc⟩ => Subtype.ext ?_⟩
    simp [Fin.sum_univ_three] at hc
    funext i
    fin_cases i <;> simp <;> omega
  exact (by decide : (119 : ℕ) ≠ 221) (((h 1547 (by decide)).mp this).2 (by decide) (by decide) (by decide +kernel))
