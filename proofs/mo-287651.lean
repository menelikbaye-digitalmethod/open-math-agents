import OMAStatements.S_mo_287651

-- Sorted roots are unique; the common interlacing takes the i-th root to be the sup over the family of the i-th roots.
open Polynomial OMA.S_mo_287651 in
theorem OMA.solution : type_of% @OMA.S_mo_287651.main := by
  rintro n (_|k) f hf H
  · exact ⟨0, nofun⟩
  have u : ∀ {p r s}, RootList n p r → RootList n p s → r = s := by
    rintro p r s ⟨hr, c, hc, rfl⟩ ⟨hs, d, hd, h⟩
    have e := fun t : Fin n → ℝ => roots_multiset_prod_X_sub_C (Finset.univ.val.map t)
    apply_fun roots at h
    simp [List.prod_ofFn] at e
    simp [roots_C_mul, hc, hd, e] at h
    simpa using h.eq_of_sortedLE hr.sortedLE_ofFn hs.sortedLE_ofFn
  choose β hβ using hf
  refine ⟨∏ i, (X - C (⨆ j, β j i)), fun j => ⟨_, β j, ⟨fun i i' h => ciSup_mono (Finite.bddAbove_range _) fun j => (hβ j).1 h, 1, one_ne_zero, by simp⟩, hβ j, fun i => le_ciSup (Finite.bddAbove_range (β · i)) j, fun i i' h => ciSup_le fun p => ?_⟩⟩
  obtain rfl | hp := eq_or_ne p j
  · exact (hβ p).1 (by omega)
  obtain ⟨g, ⟨x, y, hx, hy, h1, -⟩, x', z, hx', hz, -, h2⟩ := H p j hp
  cases u hy (hβ p)
  cases u hz (hβ j)
  cases u hx hx'
  exact (h1 i).trans (h2 i i' h)
