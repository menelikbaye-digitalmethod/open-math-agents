import OMAStatements.S_mo_475391

open OMA.S_mo_475391

private theorem permutation_le_sorted {α : Type*} [LinearOrder α]
    {xs ys : List α} (hp : xs.Perm ys) (hs : ys.SortedGE) : xs ≤ ys := by
  induction ys generalizing xs with
  | nil =>
    have hxs : xs = [] := hp.eq_nil
    subst xs
    exact le_rfl
  | cons y ys ih =>
    cases xs with
    | nil => exact le_of_lt List.Lex.nil
    | cons x xs =>
      have hm : x ∈ y :: ys := hp.mem_iff.mp (by simp)
      have hs' := hs.pairwise
      rw [List.pairwise_cons] at hs'
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact le_rfl
        · exact hs'.1 _ hm
      rcases lt_or_eq_of_le hxy with hlt | rfl
      · exact le_of_lt (List.Lex.rel hlt)
      · exact List.cons_le_cons _ (ih hp.cons_inv (List.sortedGE_iff_pairwise.mpr hs'.2))

theorem OMA.solution : type_of% @OMA.S_mo_475391.main := by
  intro m n A
  refine ⟨?_, ?_⟩
  · intro ρ σ
    have hperm : (matrixWord A ρ σ).Perm (bestForColumns A σ) :=
      (ρ.ofFn_comp_perm (rowWord A σ)).trans
        ((descendingRows A σ).ofFn_comp_perm (rowWord A σ)).symm
    have hanti : Antitone (rowWord A σ ∘ descendingRows A σ) :=
      Tuple.monotone_sort (fun i => OrderDual.toDual (rowWord A σ i))
    have hle := permutation_le_sorted hperm hanti.sortedGE_ofFn
    exact hle.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
  · obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp
      (Finset.max'_mem (Finset.univ.image (bestForColumns A))
        (Finset.univ_nonempty.image (bestForColumns A)))
    exact ⟨descendingRows A σ, σ, hσ.symm⟩
