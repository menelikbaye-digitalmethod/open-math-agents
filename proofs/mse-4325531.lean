import OMAStatements.S_mse_4325531

-- In a null set every component is a point: the component is order-connected, so it contains uIcc x y,
-- whose volume |y - x| must then be 0. With singleton components, the image is countable iff A is.
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mse_4325531.main := fun A hA => by
  rw [Set.image_congr fun x hx => Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponentIn hx, fun y hy => by
    have := measure_mono (μ := volume) (((isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn).uIcc_subset (mem_connectedComponentIn hx) hy).trans (connectedComponentIn_subset A x))
    simp [hA, Real.volume_interval] at this; linarith⟩]
  exact ⟨fun h => Set.countable_of_injective_of_countable_image Set.singleton_injective.injOn h, fun h => h.image _⟩
