import OMAStatements.S_mo_437730

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply le_antisymm
  · exact Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · have hm : Monotone (fun n => convexHull ℝ (A n)) := fun i j h => convexHull_mono (hA h)
    apply convexHull_min (Set.iUnion_mono fun n => subset_convexHull ℝ (A n))
    exact Directed.convex_iUnion hm.directed_le (fun n => convex_convexHull ℝ (A n))
