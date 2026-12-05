import OMAStatements.S_mo_317134

-- Credit: @menelikbaye-digitalmethod

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_317134.main := by
  intro n A B hA hB hAn hBn R hR
  dsimp only
  let height := fun x => R * (infDist x A / (infDist x A + infDist x B))
  constructor
  · intro hd
    have pos (x : EuclideanSpace ℝ (Fin n)) : 0 < infDist x A + infDist x B := by
      by_cases hx : x ∈ A
      · rw [infDist_zero_of_mem hx, zero_add]
        exact (hB.isClosed.notMem_iff_infDist_pos hBn).mp (Set.disjoint_left.mp hd hx)
      · exact add_pos_of_pos_of_nonneg ((hA.isClosed.notMem_iff_infDist_pos hAn).mp hx) infDist_nonneg
    have zero (x) (hx : x ∈ A) : height x = 0 := by simp [height, infDist_zero_of_mem hx]
    have full (y) (hy : y ∈ B) : height y = R := by
      have h := pos y
      rw [infDist_zero_of_mem hy, add_zero] at h
      simp [height, infDist_zero_of_mem hy, h.ne']
    refine ⟨isEmbedding_graph (continuous_const.mul ((continuous_infDist_pt A).div
      ((continuous_infDist_pt A).add (continuous_infDist_pt B)) (fun x => (pos x).ne'))),
      zero, full, ?_⟩
    intro x hx y hy
    change R ≤ max (dist x y) (dist (height x) (height y))
    rw [zero x hx, full y hy, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hR]
    exact le_max_right _ _
  · rintro ⟨_, hz, hf, _⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hR.ne ((hz x hx).symm.trans (hf x hy))
