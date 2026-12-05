import OMAStatements.S_mo_384373

open OMA.S_mo_384373 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384373.main) := by
  rintro ⟨n, w, p, q, symm, pos, _, near, far, beat⟩
  let e := p.trans q.symm
  let N := outgoing w p
  let F := fun i => outgoing w q (e i)
  let z := Fin.last n
  have align (i) : q (e i) = p i := q.apply_symm_apply _
  have nonneg (i) : 0 ≤ F i := by
    unfold F outgoing
    split
    · apply le_of_lt (pos _ _ _)
      intro he
      have hc := congrArg Fin.val (q.injective he)
      simp at hc
    · exact le_rfl
  -- In each suffix, reserve one vertex whose farthest-path edge is uncharged.
  have suffix (s : Finset (Fin (n+1))) (hz : z ∉ s) :
      ∃ r, (r = z ∨ r ∈ s) ∧ ∑ i ∈ s, N i ≤ (∑ i ∈ s, F i) + F z - F r := by
    induction s using Finset.induction_on_min with
    | empty => exact ⟨z, Or.inl rfl, by simp⟩
    | insert a s ltAll ih =>
      have ha : a ∉ s := fun h => (lt_irrefl a) (ltAll a h)
      obtain ⟨r, hr, bound⟩ := ih (fun h => hz (mem_insert_of_mem h))
      have har : a < r := by
        rcases hr with rfl | h
        · exact lt_of_le_of_ne (Fin.le_last a) (fun h => hz (h ▸ mem_insert_self a s))
        · exact ltAll _ h
      have lo := near a r har
      change N a ≤ _ at lo
      rw [sum_insert ha, sum_insert ha]
      rcases lt_or_gt_of_ne (e.injective.ne har.ne) with hf | hf
      · have hi := far (e a) (e r) hf
        rw [align, align] at hi
        change _ ≤ F a at hi
        refine ⟨r, hr.imp_right (fun h => mem_insert_of_mem h), ?_⟩
        linarith
      · have hi := far (e r) (e a) hf
        rw [align, align, symm (p r) (p a)] at hi
        change _ ≤ F r at hi
        exact ⟨a, Or.inr (mem_insert_self _ _), by linarith⟩
  obtain ⟨r, _, h⟩ := suffix (univ.erase z) (notMem_erase _ _)
  have hn : N z = 0 := by simp [N, outgoing, z]
  have hn' := sum_erase_add (s := univ) N (mem_univ z)
  have hf' := sum_erase_add (s := univ) F (mem_univ z)
  have perm : (∑ i, F i) = ∑ i, outgoing w q i := e.sum_comp (outgoing w q)
  change (∑ i, outgoing w q i) < ∑ i, N i at beat
  linarith [nonneg r]
