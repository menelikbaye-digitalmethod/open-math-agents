import OMAReductions.R_Erdos1159_erdos_1159_R1

/-! Transport incidence and the blocking set along equivalences of points and lines. -/

open Configuration
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1159_erdos_1159_R1.H1 := by
  rintro ⟨C, hC, h⟩
  refine ⟨C, hC, ?_⟩
  intro P L _ _ _ _
  let q := ProjectivePlane.order P L
  let p := Fintype.equivFinOfCardEq (ProjectivePlane.card_points P L)
  let l := Fintype.equivFinOfCardEq (ProjectivePlane.card_lines P L)
  let inc (i j : Fin (q^2+q+1)) := p.symm i ∈ l.symm j
  have rows (j) : (Finset.univ.filter fun i => inc i j).card = q+1 := by
    rw [← ProjectivePlane.pointCount_eq P (l.symm j), pointCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact Finset.card_equiv p.symm (by simp [inc])
  have cols (i) : (Finset.univ.filter fun j => inc i j).card = q+1 := by
    rw [← ProjectivePlane.lineCount_eq L (p.symm i), lineCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact Finset.card_equiv l.symm (by simp [inc])
  obtain ⟨S, hS⟩ := h q (ProjectivePlane.one_lt_order P L) inc rows cols
    (fun i j hij => l.existsUnique_congr_left.mp
      (HasLines.existsUnique_line P L _ _ (p.symm.injective.ne hij)))
    (fun i j hij => p.existsUnique_congr_left.mp
      (HasPoints.existsUnique_point P L _ _ (l.symm.injective.ne hij)))
  refine ⟨p ⁻¹' (S : Set _), fun line => ?_⟩
  let T := S.filter fun i => inc i (l line)
  have eqn : (p ⁻¹' (S : Set _) ∩ {x : P | x ∈ line}) = p ⁻¹' (T : Set _) := by
    ext x
    simp [T, inc]
  rw [eqn, Set.ncard_preimage_of_injective_subset_range p.injective (by simp), Set.ncard_coe_finset]
  exact hS (l line)
