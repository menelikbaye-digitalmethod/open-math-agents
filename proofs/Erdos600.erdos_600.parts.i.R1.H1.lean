import OMAReductions.R_Erdos600_erdos_600_parts_i_R1

-- Credit: @Oceanswave
/-! `trianglesContaining` common-neighbor bijection, `eFunction` finiteness & positivity,
and `Tendsto` bridge (`Erdos600.erdos_600.parts.i.R1.H1`). -/

open Filter SimpleGraph
open scoped Classical

private lemma card_trianglesContaining_eq {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (huv : G.Adj u v) :
    (G.trianglesContaining s(u, v)).card =
    (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card := by
  have huv_ne : u ≠ v := G.ne_of_adj huv
  let W := Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w
  have heq : G.trianglesContaining s(u, v) = W.image (fun w => ({u, v, w} : Finset (Fin n))) := by
    ext t
    simp only [SimpleGraph.trianglesContaining, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff,
      SimpleGraph.isNClique_iff, Finset.mem_image, W, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hclq, hcard3⟩, hsub⟩
      have hu_t : u ∈ t := hsub (by simp)
      have hv_t : v ∈ t := hsub (by simp)
      have hpair_sub : ({u, v} : Finset (Fin n)) ⊆ t := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hdiff_card : (t \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, hcard3, Finset.card_pair huv_ne]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hw_mem : w ∈ t \ {u, v} := by rw [hw_eq]; exact Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      obtain ⟨hw_t, hwu, hwv⟩ := hw_mem
      refine ⟨w, ⟨hclq hu_t hw_t (Ne.symm hwu), hclq hv_t hw_t (Ne.symm hwv)⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl) <;> assumption
      · intro hx
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hxv : x = v
          · exact Or.inr (Or.inl hxv)
          · have hx_diff : x ∈ t \ {u, v} := by
              rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨hx, by push Not; exact ⟨hxu, hxv⟩⟩
            rw [hw_eq, Finset.mem_singleton] at hx_diff
            exact Or.inr (Or.inr hx_diff)
    · rintro ⟨w, ⟨huw, hvw⟩, rfl⟩
      have hwu : w ≠ u := (G.ne_of_adj huw).symm
      have hwv : w ≠ v := (G.ne_of_adj hvw).symm
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals try exact (hxy rfl).elim
        · exact huv
        · exact huw
        · exact huv.symm
        · exact hvw
        · exact huw.symm
        · exact hvw.symm
      · rw [Finset.card_insert_of_notMem (by simp [huv_ne, hwu.symm]),
          Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
      · intro x hx
        simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> simp
  rw [heq]
  refine Finset.card_image_of_injOn ?_
  intro w₁ hw₁ w₂ hw₂ heq_set
  dsimp only at heq_set
  have hw₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
  have h1 : w₁ ∈ ({u, v, w₂} : Finset (Fin n)) := by rw [← heq_set]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with rfl | rfl | h12
  · exact (G.loopless.irrefl w₁ hw₁'.1).elim
  · exact (G.loopless.irrefl w₁ hw₁'.2).elim
  · exact h12

private lemma eFunction_set_nonempty (n r : ℕ) : {e : ℕ | Erdos600.Erdos600Prop n e r}.Nonempty := by
  refine ⟨Fintype.card (Sym2 (Fin n)) + 1, fun G hG _ => ?_⟩
  have hle : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  omega

private lemma eFunction_pos (n r : ℕ) : 1 ≤ Erdos600.eFunction n r := by
  unfold Erdos600.eFunction
  have hmem := Nat.sInf_mem (eFunction_set_nonempty n r)
  by_contra h0
  have hzero : sInf {e : ℕ | Erdos600.Erdos600Prop n e r} = 0 := by omega
  rw [hzero] at hmem
  obtain ⟨uv, huv, _⟩ := hmem (⊥ : SimpleGraph (Fin n)) (by omega) (by simp)
  simp at huv

theorem OMA.solution : OMA.R_Erdos600_erdos_600_parts_i_R1.H1 := by
  intro h2 r hr
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨N, hN⟩ := h2 r M hr
  refine ⟨N, fun n hn => ?_⟩
  have hpos : 1 ≤ Erdos600.eFunction n r := eFunction_pos n r
  let e := Erdos600.eFunction n r - 1
  have he_lt : e < Erdos600.eFunction n r := by omega
  have hnot_prop : ¬ Erdos600.Erdos600Prop n e r := fun h => by
    have hle : Erdos600.eFunction n r ≤ e := Nat.sInf_le (s := {e | Erdos600.Erdos600Prop n e r}) h
    omega
  unfold Erdos600.Erdos600Prop at hnot_prop
  push Not at hnot_prop
  obtain ⟨G, hGe, hG_tri, hG_lt⟩ := hnot_prop
  have hG_cond : ∀ u v : Fin n, G.Adj u v →
      1 ≤ (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card ∧
      (Finset.univ.filter fun w : Fin n => G.Adj u w ∧ G.Adj v w).card < r := by
    intro u v huv
    have hmem_e : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    rw [← card_trianglesContaining_eq G huv]
    exact ⟨Finset.card_pos.mpr (hG_tri s(u, v) hmem_e), hG_lt s(u, v) hmem_e⟩
  obtain ⟨H, hHe, hH_cond⟩ := hN n hn e ⟨G, hGe, hG_cond⟩
  have hnot_prop1 : ¬ Erdos600.Erdos600Prop n (e + M) (r + 1) := by
    intro hprop
    have hH_tri : ∀ uv ∈ H.edgeFinset, (H.trianglesContaining uv).Nonempty := by
      intro uv huv
      have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
      have hadj : H.Adj uv.out.1 uv.out.2 := by
        have hmem : s(uv.out.1, uv.out.2) ∈ H.edgeFinset := by rwa [hout]
        exact SimpleGraph.mem_edgeFinset.mp hmem
      rw [← hout]
      exact Finset.card_pos.mp (by rw [card_trianglesContaining_eq H hadj]; exact (hH_cond _ _ hadj).1)
    obtain ⟨uv, huv, hge⟩ := hprop H hHe hH_tri
    have hout : s(uv.out.1, uv.out.2) = uv := Quot.out_eq uv
    have hadj : H.Adj uv.out.1 uv.out.2 := by
      have hmem : s(uv.out.1, uv.out.2) ∈ H.edgeFinset := by rwa [hout]
      exact SimpleGraph.mem_edgeFinset.mp hmem
    rw [← hout, card_trianglesContaining_eq H hadj] at hge
    have hlt := (hH_cond _ _ hadj).2
    omega
  have hlt_e1 : e + M < Erdos600.eFunction n (r + 1) := by
    by_contra hle
    have hle' : Erdos600.eFunction n (r + 1) ≤ e + M := by omega
    have hmem := Nat.sInf_mem (eFunction_set_nonempty n (r + 1))
    apply hnot_prop1
    intro K hKe hKtri
    exact hmem K (hle'.trans hKe) hKtri
  have hdiff : M + Erdos600.eFunction n r ≤ Erdos600.eFunction n (r + 1) := by omega
  have hdiff_r : (M : ℝ) + (Erdos600.eFunction n r : ℝ) ≤ (Erdos600.eFunction n (r + 1) : ℝ) := by
    exact_mod_cast hdiff
  linarith
