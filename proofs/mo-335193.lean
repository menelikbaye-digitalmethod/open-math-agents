import OMAStatements.S_mo_335193
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  ext v w
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, OMA.S_mo_335193.orientedIncidence, SimpleGraph.lapMatrix,
    Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hvw : v = w
  · subst hvw
    have hterm : ∀ e : Sym2 V, ((if e ∈ G.incidenceSet v then (if v = e.out.1 then (1 : ℤ) else -1)
        else 0) * (if e ∈ G.incidenceSet v then (if v = e.out.1 then (1 : ℤ) else -1) else 0)) =
        if e ∈ G.incidenceSet v then 1 else 0 := by
      intro e; split_ifs <;> norm_num
    simp only [hterm, Finset.sum_boole, if_true, G.loopless.irrefl v, if_false, sub_zero]
    have : (Finset.univ.filter (fun e => e ∈ G.incidenceSet v)) = G.incidenceFinset v := by
      ext e; simp [SimpleGraph.mem_incidenceFinset]
    rw [this, G.card_incidenceFinset_eq_degree]
  · simp only [hvw, if_false, zero_sub]
    by_cases hadj : G.Adj v w
    · simp only [hadj, if_true]
      rw [Finset.sum_eq_single s(v, w)]
      · have hv : s(v, w) ∈ G.incidenceSet v := ⟨hadj, Sym2.mem_mk_left v w⟩
        have hw : s(v, w) ∈ G.incidenceSet w := ⟨hadj, Sym2.mem_mk_right v w⟩
        simp only [hv, hw, if_true]
        have hout : s((s(v, w)).out.1, (s(v, w)).out.2) = s(v, w) := by
          rw [Sym2.mk, Prod.mk.eta]; exact Quot.out_eq _
        rcases Sym2.eq_iff.1 hout with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; simp [Ne.symm hvw]
        · rw [h1]; simp [hvw]
      · intro e _ he
        have hinter := G.incidenceSet_inter_incidenceSet_of_adj hadj
        by_cases h1 : e ∈ G.incidenceSet v
        · by_cases h2 : e ∈ G.incidenceSet w
          · exfalso; apply he
            have : e ∈ G.incidenceSet v ∩ G.incidenceSet w := ⟨h1, h2⟩
            rw [hinter] at this; exact this
          · simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hadj, if_false, neg_zero]
      apply Finset.sum_eq_zero
      intro e _
      have hinter := G.incidenceSet_inter_incidenceSet_of_not_adj hadj hvw
      by_cases h1 : e ∈ G.incidenceSet v
      · by_cases h2 : e ∈ G.incidenceSet w
        · exfalso
          have : e ∈ G.incidenceSet v ∩ G.incidenceSet w := ⟨h1, h2⟩
          rw [hinter] at this; exact this
        · simp [h2]
      · simp [h1]
