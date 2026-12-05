import OMAStatements.S_arxiv_2611_30506

open OMA.S_arxiv_2611_30506

private theorem atMostOneIndex : Subsingleton (Index 2 3) := by
  constructor
  intro x y
  have all_one (z : Index 2 3) (i : Fin 2) : z.val i = 1 := by
    obtain ⟨hz, hsum⟩ := z.property
    rw [Fin.sum_univ_two] at hsum
    have h0 := hz 0
    have h1 := hz 1
    apply Fin.ext
    fin_cases i <;> norm_num <;> omega
  apply Subtype.ext
  funext i
  rw [all_one x i, all_one y i]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_30506.main) := by
  intro h
  have := atMostOneIndex
  have hcard : Fintype.card (Index 2 3) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr atMostOneIndex
  have hdim : Module.finrank ℂ (solutionSpace 2 3) ≤ 1 := by
    calc
      _ ≤ Module.finrank ℂ (Index 2 3 → ℂ) := Submodule.finrank_le _
      _ ≤ 1 := by simpa using hcard
  have := h 2 3 (by decide) (by decide)
  norm_num at this
  omega
