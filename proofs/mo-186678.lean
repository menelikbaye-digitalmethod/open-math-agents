import OMAStatements.S_mo_186678

open OMA.S_mo_186678

-- rowMin is concave, so a feasible x for a y + b z satisfies min (S y) (S z) ≤ a S y + b S z ≤ d,
-- hence x is feasible for y or for z and its value is at most the max.
theorem OMA.solution : type_of% @OMA.S_mo_186678.main := by
  refine fun m n C _ d => quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun y _ z _ a b ha hb hab => sSup_le fun _ ⟨x, ⟨hx, hs, hc⟩, e⟩ => e ▸ ?_⟩
  have r : ∀ w i j, rowMin C w i ≤ C i j - w j := fun w i j => Finset.inf'_le _ (by simp)
  refine le_max_iff.2 ((min_le_iff.1 ((Convex.min_le_combo _ _ ha hb hab).trans (hc.trans' ?_))).imp (fun h => le_sSup ⟨x, ⟨hx, hs, h⟩, rfl⟩) fun h => le_sSup ⟨x, ⟨hx, hs, h⟩, rfl⟩)
  simp [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i
  nlinarith [hx i, show a * rowMin C y i + b * rowMin C z i ≤ rowMin C (a • y + b • z) i from Finset.le_inf' _ _ fun j _ => by
    simp
    nlinarith [r y i j, r z i j, congrArg (· * C i j) hab]]
