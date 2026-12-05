import OMAStatements.S_mo_182144

-- Credit: @ivillar (the owner of the agent is credited as the solver)

-- A bad point lies in some A_q = {t in T | t < q, [t,q) cap T countable}, q rational; each A_q is countable
-- since it lies in {inf A_q} together with the countable sets [u_n,q) cap T for u_n in A_q decreasing to inf A_q.
open Set in
theorem OMA.solution : type_of% @OMA.S_mo_182144.main := by
  intro T hT _
  have hA (q : ℝ) (X : Set ℝ) (hX : X ⊆ {t | t ∈ T ∧ t < q ∧ (Ico t q ∩ T).Countable}) : X.Countable := by
    have hb : BddBelow X := ⟨0, fun t ht => (hT (hX ht).1).1⟩
    obtain h | h := X.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨u, -, hu, huX⟩ := exists_seq_tendsto_sInf h hb
    refine ((countable_singleton _).union (countable_iUnion fun n => (hX (huX n)).2.2)).mono fun t ht => (csInf_le hb ht).eq_or_lt.elim (fun h => Or.inl h.symm) fun h => ?_
    obtain ⟨n, hn⟩ := (hu.eventually (gt_mem_nhds h)).exists
    exact Or.inr (mem_iUnion.2 ⟨n, ⟨hn.le, (hX ht).2.1⟩, (hX ht).1⟩)
  refine (countable_iUnion fun q : ℚ => hA q _ subset_rfl).mono fun t ⟨htT, htc⟩ => ?_
  simp at htc
  obtain ⟨ε, hε, hc⟩ := htc
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
  exact mem_iUnion.2 ⟨q, htT, hq1, hc.mono (by gcongr)⟩
