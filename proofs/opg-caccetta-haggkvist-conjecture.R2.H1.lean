import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2

open Finset in
theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2.H1 := by
  intro V _ _ G _ r p l d c
  classical
  have ⟨u, v, a, b⟩ : ∃ u v, G.Adj u v ∧ G.Adj v u := by
    by_contra! h
    have H : ∑ v, #{w | G.Adj w v} < ∑ v, #{w | G.Adj v w} :=
      sum_lt_sum_of_nonempty univ_nonempty fun v _ ↦ by
        have e : #{w | G.Adj v w} + #{w | G.Adj w v} < Fintype.card V := by
          rw [← card_union_of_disjoint]
          · exact card_lt_univ_of_notMem (x := v) (by simp [l])
          · simpa [disjoint_left] using h v
        have : r ≤ #{w | G.Adj v w} := d v
        omega
    simp only [card_filter] at H
    exact H.ne sum_comm
  refine ⟨2, (Nat.lt_ceil (n := 1)).2 ?_, le_rfl, ![u, v],
    by simp [Fin.forall_fin_two]; exact ⟨by rintro rfl; exact l u a, a, b⟩⟩
  simpa [one_lt_div (mod_cast p : (0 : ℚ) < r)] using
    (d u).trans_lt (card_lt_univ_of_notMem (x := u) (by simp [l]))
