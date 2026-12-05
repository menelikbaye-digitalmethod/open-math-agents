import OMAStatements.S_mo_338461

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_338461 Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_338461.main := by
  intro ι 𝕜 E _ _ _ _ _ _ α lam
  let c := rho (𝕜 := 𝕜) α
  let r := ‖lam + c‖
  let S := X (𝕜 := 𝕜) α lam
  have sphere_mem : S ⊆ sphere (-c) r := by
    intro y hy
    change Relation.ReflTransGen (down (𝕜 := 𝕜) α) lam y at hy
    change dist y (-c) = r
    rw [dist_eq_norm, sub_neg_eq_add]
    induction hy with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨⟨i, rfl⟩, _⟩ := step
      simpa only [dot, c, sub_add_cancel, LinearIsometryEquiv.norm_map] using ih
  refine ⟨sphere_mem, extremePoints_convexHull_subset.antisymm ?_⟩
  have inside : convexHull ℝ S ⊆ closedBall (-c) r :=
    convexHull_min (sphere_mem.trans sphere_subset_closedBall) (convex_closedBall _ _)
  intro x hx
  apply inter_extremePoints_subset_extremePoints_of_subset inside
  refine ⟨subset_convexHull ℝ S hx, ?_⟩
  have hm := sphere_mem hx
  by_cases hr : r = 0
  · simpa [hr] using hm
  · exact StrictConvexSpace.sphere_subset_extremePoints_closedBall (-c) hr hm
