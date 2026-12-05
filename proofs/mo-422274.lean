import OMAStatements.S_mo_422274

open OMA.S_mo_422274 Set Metric

-- Upper bound: hausdorffDist A B is at most diam (A ∪ B) = diam A. Least: dist x y is at most
-- hausdorffDist A {y}, and singletons are doubling and satisfy the covering bound vacuously.
theorem OMA.solution : type_of% @OMA.S_mo_422274.main := fun X _ _ A hc hn C d _ _ => by
  have b := hc.isBounded
  constructor <;> refine
    ⟨fun _ ⟨B, hs, hb, _, _, e⟩ => e ▸
      (hausdorffDist_le_diam hn b hb (b.subset hs)).trans (diam_mono ?_ b),
    fun u hu => diam_le_of_forall_dist_le_of_nonempty hn fun x hx y hy =>
      (hu ⟨{y}, ?_, ?_, ⟨1, fun _ _ _ _ => (coveringNumber_subset_le inter_subset_left).trans ?_⟩, ?_, rfl⟩).trans'
       (infDist_singleton (x := x) ▸ infDist_le_hausdorffDist_of_mem hx (hausdorffEDist_ne_top_of_nonempty_of_bounded hn ?_ b ?_))⟩ <;>
  simp_all [CoverBound]
