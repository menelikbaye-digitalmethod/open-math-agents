import OMAStatements.S_mo_265382

theorem OMA.solution : type_of% @OMA.S_mo_265382.main := by
  intro K _ _ _ hng α β _ hconj hgen ⟨b, c, hp⟩
  have ha := minpoly.aeval ℚ α
  have hb := hconj.aeval_eq_zero
  rw [hp] at ha hb; simp at ha hb
  have hs : β = α ∨ β = -α := by
    by_contra! h
    have hd : α ^ 2 - β ^ 2 ≠ 0 := by
      rw [sq_sub_sq]; exact mul_ne_zero (fun e => h.2 (by linear_combination e)) (sub_ne_zero.2 h.1.symm)
    have hsum := (mul_eq_zero.1 (show (α ^ 2 - β ^ 2) * (α ^ 2 + β ^ 2 + b) = 0 by linear_combination ha - hb)).resolve_left hd
    have hb' : (b : K) = -(α ^ 2 + β ^ 2) := by linear_combination hsum
    have hc' : (c : K) = α ^ 2 * β ^ 2 := by rw [hb'] at ha; linear_combination ha
    have hf : (minpoly ℚ α).map (algebraMap ℚ K) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (-α)) *
        (Polynomial.X - Polynomial.C β) * (Polynomial.X - Polynomial.C (-β)) := by
      rw [hp]; simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C]
      change Polynomial.X ^ 4 + Polynomial.C (b : K) * Polynomial.X ^ 2 + Polynomial.C (c : K) = _
      rw [hb', hc']; simp only [map_neg, map_add, map_mul, map_pow]; ring
    have : (minpoly ℚ α).IsSplittingField ℚ K := isSplittingField_iff_intermediateField.2
      ⟨hf ▸ (((Polynomial.Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)).mul (.X_sub_C _), by
        apply top_unique; rw [← hgen]; apply IntermediateField.adjoin.mono
        exact Set.singleton_subset_iff.2
          ((Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))).2 (minpoly.aeval ℚ α))⟩
    exact hng (isGalois_iff.2 ⟨inferInstance, Normal.of_isSplittingField (minpoly ℚ α)⟩)
  refine ⟨hs, ?_⟩
  rcases hs with rfl | rfl
  · simp
  · exact le_antisymm (Algebra.adjoin_le <| by
      rintro _ (rfl | rfl)
      · exact Algebra.subset_adjoin rfl
      · exact neg_mem (Algebra.subset_adjoin rfl)) (Algebra.adjoin_mono (by simp))
