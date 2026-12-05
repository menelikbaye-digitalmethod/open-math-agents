import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3



open Finset Erdos142


private theorem fiber_free {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) : (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hT ap
  obtain ⟨a,d,hcard,eq⟩ := ap
  have hterms (i : ℕ) (hi : i < k) : a+i*d ∈ T := by
    rw [eq]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! hbad
    have dz : d = 0 := by omega
    have single : T = {a} := by
      apply Set.Subset.antisymm
      · rw [eq,dz]
        rintro _ ⟨i,_,rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa [dz] using hterms 0 (by omega)
    have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
    exact hk'.ne (by simpa [single] using hcard)
  exact (h ⟨a,d,hd,fun i hi => hT (hterms i hi)⟩).elim

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3.H1 := by
  intro k M q hk _ f colors none
  let B (j : ℕ) := (Icc 1 M).filter (fun x => f x = j)
  have cap (j : ℕ) : (B j).card ≤ r k M := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply le_csSup
    · refine ⟨M, ?_⟩
      rintro _ ⟨T,hT,_,rfl⟩
      simpa using card_le_card hT
    refine ⟨B j,filter_subset _ _,fiber_free (by omega) ?_,rfl⟩
    rintro ⟨a,d,hd,h⟩
    have ha0 : a ∈ B j := by simpa only [zero_mul, add_zero] using h 0 (by omega)
    have ha : f a = j := (mem_filter.mp ha0).2
    exact none ⟨a,d,hd,fun i hi => ⟨(mem_filter.mp (h i hi)).1,
      (mem_filter.mp (h i hi)).2.trans ha.symm⟩⟩
  calc
    M = (Icc 1 M).card := (Nat.card_Icc 1 M).symm
    _ = ∑ j ∈ range q, (B j).card :=
      card_eq_sum_card_fiberwise (fun x hx => mem_range.mpr (colors x hx))
    _ ≤ ∑ _ ∈ range q, r k M := sum_le_sum (fun j _ => cap j)
    _ = _ := by simp
