import OMAReductions.R_RingelConjecture_ringel_conjecture_R1_H1_R1

-- Step RingelConjecture.ringel_conjecture.R1.H1.R1.H1: hypothesis H1 of reduction RingelConjecture.ringel_conjecture.R1.H1.R1

/-! Label the path positions 0, m, 1, m-1, 2, ... (i even: i/2, i odd: m - i/2); the edge between positions i and i+1 then gets difference m - i, so the differences are exactly 1..m. -/

theorem OMA.pathLabel_diff (m i : ℕ) (hi : i + 1 ≤ m) :
    Int.natAbs (((if i % 2 = 0 then i / 2 else m - i / 2 : ℕ) : ℤ) -
      ((if (i + 1) % 2 = 0 then (i + 1) / 2 else m - (i + 1) / 2 : ℕ) : ℤ)) = m - i := by
  split_ifs <;> omega

theorem OMA.pathLabel_le (m i : ℕ) (hi : i ≤ m) :
    (if i % 2 = 0 then i / 2 else m - i / 2) ≤ m := by
  split_ifs <;> omega

theorem OMA.pathLabel_inj (m i j : ℕ) (hi : i ≤ m) (hj : j ≤ m)
    (h : (if i % 2 = 0 then i / 2 else m - i / 2) = (if j % 2 = 0 then j / 2 else m - j / 2)) :
    i = j := by
  split_ifs at h <;> omega

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1.H1 := by
  intro V _ _ T _ hT ⟨σ, hσ⟩
  have hm : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  refine ⟨fun v => if (σ v : ℕ) % 2 = 0 then (σ v : ℕ) / 2
    else T.edgeFinset.card - (σ v : ℕ) / 2, ?_, ?_, ?_⟩
  · intro a b h
    apply σ.injective
    apply Fin.ext
    have ha := (σ a).isLt
    have hb := (σ b).isLt
    exact OMA.pathLabel_inj _ _ _ (by omega) (by omega) h
  · intro v
    have := (σ v).isLt
    exact OMA.pathLabel_le _ _ (by omega)
  · ext d
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hσ] at hx
        simp only [Sym2.lift_mk]
        rcases hx with h | h
        · rw [← h, OMA.pathLabel_diff _ _ (by omega)]
          omega
        · rw [← h, ← Int.natAbs_neg, neg_sub, OMA.pathLabel_diff _ _ (by omega)]
          omega
    · rintro ⟨h1, h2⟩
      refine ⟨s(σ.symm ⟨T.edgeFinset.card - d, by omega⟩,
        σ.symm ⟨T.edgeFinset.card - d + 1, by omega⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hσ]
        left
        simp only [Equiv.apply_symm_apply]
      · simp only [Sym2.lift_mk, Equiv.apply_symm_apply]
        rw [OMA.pathLabel_diff _ _ (by omega)]
        omega
