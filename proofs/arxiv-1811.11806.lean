import OMAStatements.S_arxiv_1811_11806

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_11806.main := by
  classical
  intro V _ G _ f hf hbound
  let N := (Fintype.card V + (univ : Finset V).sup (fun v => (f v).den)).factorial
  have hN : 0 < N := Nat.factorial_pos _
  have hden (v : V) : (f v).den ∣ N :=
    Nat.dvd_factorial (f v).den_pos
      ((le_sup (f := fun v => (f v).den) (mem_univ v)).trans (Nat.le_add_left _ _))
  have hdeg (v : V) : G.degree v + 1 ∣ N :=
    Nat.dvd_factorial (by omega)
      ((Nat.succ_le_of_lt (G.degree_lt_card_verts v)).trans (Nat.le_add_right _ _))
  let need (v : V) := N / (G.degree v + 1)
  have hmul (v : V) : (G.degree v + 1) * need v = N :=
    Nat.mul_div_cancel' (hdeg v)
  have hneed (v : V) : (N : ℚ) * f v ≤ (need v : ℚ) := by
    have h := mul_le_mul_of_nonneg_left (hbound v) (show (0 : ℚ) ≤ N by positivity)
    have heq : ((G.degree v : ℚ) + 1) * (need v : ℚ) = N := by exact_mod_cast hmul v
    have hd : (0 : ℚ) < (G.degree v : ℚ) + 1 := by positivity
    refine h.trans_eq ?_
    rw [mul_one_div, div_eq_iff hd.ne']
    linarith
  have partialColoring (S : Finset V) :
      ∃ colors : V → Finset (Fin N),
        (∀ v ∈ S, (colors v).card = need v) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → Disjoint (colors u) (colors v)) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun v => G.degree v) hS
        obtain ⟨c, hc, hdisj⟩ := ih (S.erase v) (erase_ssubset hv)
        let neighbors := (S.erase v).filter (G.Adj v)
        let forbidden := neighbors.biUnion c
        have hncard : neighbors.card ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          exact card_le_card fun u hu => (G.mem_neighborFinset v u).mpr (mem_filter.mp hu).2
        have hforbid : forbidden.card ≤ G.degree v * need v := by
          apply (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hncard)
          intro u hu
          have huS := (mem_filter.mp hu).1
          rw [hc u huS]
          exact Nat.div_le_div_left (Nat.succ_le_succ (hmin u (mem_of_mem_erase huS))) (by omega)
        have hfree : need v ≤ ((univ : Finset (Fin N)) \ forbidden).card := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
          have h := hmul v
          rw [Nat.add_mul, one_mul] at h
          omega
        obtain ⟨available, havail, hcard⟩ := exists_subset_card_eq hfree
        have hfresh (u : V) (hu : u ∈ S.erase v) (hadj : G.Adj v u) :
            Disjoint available (c u) := by
          rw [Finset.disjoint_left]
          intro z hz hzu
          have hnot := (mem_sdiff.mp (havail hz)).2
          exact hnot (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hu, hadj⟩, hzu⟩)
        refine ⟨Function.update c v available, ?_, ?_⟩
        · intro u hu
          by_cases heq : u = v
          · subst u
            simpa using hcard
          · simpa [Function.update_of_ne heq] using hc u (mem_erase.mpr ⟨heq, hu⟩)
        · intro x hx y hy hxy
          by_cases hxv : x = v
          · subst x
            have hyv : y ≠ v := (G.ne_of_adj hxy).symm
            simpa [Function.update_of_ne hyv] using hfresh y (mem_erase.mpr ⟨hyv, hy⟩) hxy
          · by_cases hyv : y = v
            · subst y
              simpa [Function.update_of_ne hxv] using
                (hfresh x (mem_erase.mpr ⟨hxv, hx⟩) hxy.symm).symm
            · simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using
                hdisj x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy
      · rw [not_nonempty_iff_eq_empty.mp hS]
        exact ⟨fun _ => ∅, by simp, by simp⟩
  obtain ⟨c, hc, hd⟩ := partialColoring univ
  refine ⟨N, hN, ?_, c, fun v => (hc v (mem_univ v)) ▸ hneed v,
    fun u v huv => hd u (mem_univ u) v (mem_univ v) huv⟩
  intro v
  obtain ⟨k, hk⟩ := hden v
  refine ⟨(k : ℤ) * (f v).num, ?_⟩
  have hd0 : ((f v).den : ℚ) ≠ 0 := by exact_mod_cast (f v).den_ne_zero
  push_cast
  calc
    (k : ℚ) * (f v).num = (k : ℚ) * ((f v).den * f v) := by
      congr 1
      symm
      rw [mul_comm]
      exact ((div_eq_iff hd0).mp (Rat.num_div_den (f v))).symm
    _ = (N : ℚ) * f v := by rw [hk, Nat.cast_mul]; ring
