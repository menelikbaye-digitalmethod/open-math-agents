import OMAStatements.S_arxiv_2609_22407

open Set Metric

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_22407.main := by
  intro n Ω C ho hc _ hC x hx ξ hξ hnear
  have hξout : ξ ∉ Ω := by
    have h := hξ.2
    rwa [ho.interior_eq] at h
  have hproper : Ω ≠ univ := fun h => hξout (h ▸ mem_univ ξ)
  have hξcl : ξ ∈ closure Ω := frontier_subset_closure hξ
  have segment_mem (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ Ω) (t : ℝ)
      (ht₀ : 0 ≤ t) (ht₁ : t < 1) : (1 - t) • y + t • ξ ∈ Ω := by
    rw [← ho.interior_eq]
    exact hc.combo_interior_closure_mem_interior
      (ho.interior_eq.symm ▸ hy) hξcl (sub_pos.mpr ht₁) ht₀ (by ring)
  refine ⟨segment_mem x hx, ?_⟩
  intro t ht₀ ht₁
  let z := (1 - t) • x + t • ξ
  let r := infDist x (frontier Ω)
  have hcoef : 0 < 1 - t := sub_pos.mpr ht₁
  have hball : ball x r ⊆ Ω := by
    obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
    have hr : r ≤ infDist x Ωᶜ := hdist ▸ infDist_le_dist_of_mem hy
    exact (ball_subset_ball hr).trans ball_infDist_compl_subset
  have hnew : ball z ((1 - t) * r) ⊆ Ω := by
    intro w hw
    let y := x + (1 - t)⁻¹ • (w - z)
    have hy : y ∈ ball x r := by
      apply mem_ball.mpr
      have hw' := mem_ball.mp hw
      rw [dist_eq_norm] at hw' ⊢
      change ‖x + (1 - t)⁻¹ • (w - z) - x‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcoef),
        ← div_eq_inv_mul]
      exact (div_lt_iff₀ hcoef).mpr (by simpa [mul_comm] using hw')
    have he : (1 - t) • y + t • ξ = w := by
      dsimp [y]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hcoef.ne', one_smul]
      dsimp [z]
      abel
    rw [← he]
    exact segment_mem y (hball hy) t ht₀.le ht₁
  have hinf : (1 - t) * r ≤ infDist z (frontier Ω) := by
    apply (le_infDist ⟨ξ, hξ⟩).mpr
    intro y hy
    by_contra! h
    have hyo : y ∉ Ω := by
      have h' := hy.2
      rwa [ho.interior_eq] at h'
    exact hyo (hnew (mem_ball.mpr (dist_comm z y ▸ h)))
  have hbase : dist x ξ / C ≤ r := by
    apply (div_le_iff₀ (by linarith : 0 < C)).mpr
    simpa [r, mul_comm] using hnear.le
  have hmin : min t (1 - t) * (dist x ξ / C) ≤ (1 - t) * r :=
    mul_le_mul (min_le_right _ _) hbase (by positivity) hcoef.le
  calc
    (1 / C) * min t (1 - t) * dist x ξ = min t (1 - t) * (dist x ξ / C) := by ring
    _ ≤ (1 - t) * r := hmin
    _ ≤ infDist z (frontier Ω) := hinf
