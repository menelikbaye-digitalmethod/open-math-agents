import OMAStatements.S_oeis_a034917

-- n = 2: det >= -1 for persymmetric {-1,0,1} matrices (N 0 0 = N 1 1, so det = N 1 1^2 - N 0 1 * N 1 0),
-- attained by [[0,1],[1,0]], which has a zero entry.
open OMA.S_oeis_a034917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a034917.main) := fun h => by
  have hM : Adm 2 !![0, 1; 1, 0] := by constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide
  have hd : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by simp [Matrix.det_fin_two]
  have hl : ∀ d ∈ {d : ℤ | ∃ N, Adm 2 N ∧ N.det = d}, -1 ≤ d := by
    rintro _ ⟨N, hN, rfl⟩
    rw [Matrix.det_fin_two, show N 0 0 = N 1 1 from hN.1 0 0]
    rcases hN.2 0 1 with h1|h1|h1 <;> rcases hN.2 1 0 with h2|h2|h2 <;> simp [h1, h2] <;> nlinarith [sq_nonneg (N 1 1)]
  exact h.1 2 (by decide) _ hM (by rw [a, le_antisymm (csInf_le ⟨-1, hl⟩ ⟨_, hM, hd⟩) (le_csInf ⟨_, _, hM, hd⟩ hl), hd, neg_neg]) 0 0 (by decide)
