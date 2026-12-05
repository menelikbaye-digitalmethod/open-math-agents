import OMAReductions.R_opg_chords_of_longest_cycles_R2

open SimpleGraph OMA.S_opg_chords_of_longest_cycles

private lemma degree_ge_three_of_connected_after_deletion {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsKConnected G 3) (v : V) :
    3 ≤ G.degree v := by
  classical
  by_contra! hdeg
  let S := G.neighborFinset v
  have hS : S.card < 3 := hdeg
  have hsmall : (insert v S).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have h := Finset.card_insert_le v S
    have hV := hG.1
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  simp only [Finset.mem_insert, not_or] at hw
  let v' : ↥((↑S : Set V)ᶜ) := ⟨v, G.notMem_neighborFinset_self v⟩
  let w' : ↥((↑S : Set V)ᶜ) := ⟨w, hw.2⟩
  let : Nontrivial ↥((↑S : Set V)ᶜ) :=
    ⟨⟨v', w', fun h => hw.1 (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨z, hz⟩ := (hG.2 S hS).preconnected.exists_adj_of_nontrivial v'
  exact z.property (G.mem_neighborFinset v z.val |>.mpr hz)

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2.H1 := by
  classical
  intro V _ _ G hG hHam u c hc
  obtain ⟨v, d, hd⟩ := hHam (by have h := hG.1; omega)
  have hlo : Fintype.card V ≤ c.length := hd.length_eq ▸ hc.2 v d hd.isCycle
  have hhi : c.length ≤ Fintype.card V := by
    rw [← Walk.length_tail_add_one hc.1.not_nil]
    exact hc.1.isPath_tail.length_lt
  have hcHam : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc.1, le_antisymm hhi hlo⟩
  have hsum : 3 * Fintype.card V ≤ 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa [mul_comm] using
      (Finset.sum_le_sum (s := Finset.univ) fun w _ => degree_ge_three_of_connected_after_deletion G hG w)
  have hcard : c.edges.toFinset.card < G.edgeFinset.card := by
    have h := c.edges.toFinset_card_le
    rw [Walk.length_edges] at h
    have hV := hG.1
    omega
  obtain ⟨e, he, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact ⟨x, y, mem_edgeFinset.mp he, hcHam.mem_support x, hcHam.mem_support y,
      fun h => hnot (List.mem_toFinset.mpr h)⟩
