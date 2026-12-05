import OMAStatements.S_arxiv_1806_01163

open Filter Set OMA.S_arxiv_1806_01163
open scoped Topology RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_01163.main := by
  intro E _ _ _ A B hA hB kA kB _ _
  have expB {C : Set E} {x p : E} (hp : p ∈ C) (hx : Nontrivial E → x ≠ p)
      (h : ∀ y ∈ C, ‖y - p‖ ^ 2 ≤ 2 * (⟪x - p, p⟫ - ⟪x - p, y⟫)) : ExposedProjection C x p :=
    ⟨hp, fun y hy => by
        rw [dist_eq_norm, dist_eq_norm]; refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) ?_
        have H := h y hy; have hn := sq_nonneg ‖y - p‖
        simp only [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm y p] at H hn ⊢; linarith,
      hx, fun y hy => by linarith [h y hy, sq_nonneg ‖y - p‖],
      fun u hu hl => Metric.tendsto_atTop.2 fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (ε ^ 2 / 2) (by positivity)
        refine ⟨N, fun n hn => ?_⟩
        have H := hN n hn; rw [Real.dist_eq, abs_lt] at H; rw [dist_eq_norm]
        nlinarith [h (u n) (hu n), H.1, norm_nonneg (u n - p)]⟩
  let s := A ×ˢ B; have ks := kA.prod kB
  let v (r : E × E) := r.1 + r.1 + r.2 + r.2
  let bad := ((fun r : E × E => r.1 - v r) '' s) ∪ ((fun r : E × E => r.2 - v r) '' s)
  obtain ⟨b, hb⟩ : ∃ b : E, Nontrivial E → b ∉ bad := by
    by_cases hE : Nontrivial E
    · obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem bad).1 ((ks.image (by dsimp [v]; fun_prop)).union (ks.image (by dsimp [v]; fun_prop))).ne_univ
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hE h).elim⟩
  let F (r : E × E) := ‖r.1‖ ^ 2 + ‖r.2‖ ^ 2 + 4 * ⟪r.1, r.2⟫ + 2 * ⟪b, r.1 + r.2⟫
  obtain ⟨⟨p, q⟩, hr, hm⟩ := ks.exists_isMaxOn (hA.prod hB) (f := F) (by dsimp [F]; fun_prop)
  let x := v (p, q) + b
  refine ⟨x, p, q,
    expB hr.1 (fun hne he => hb hne (.inl ⟨(p, q), hr, sub_eq_iff_eq_add.2 (by simpa [x, add_comm] using he.symm)⟩)) fun y hy => ?_,
    expB hr.2 (fun hne he => hb hne (.inr ⟨(p, q), hr, sub_eq_iff_eq_add.2 (by simpa [x, add_comm] using he.symm)⟩)) fun y hy => ?_⟩
  · have H := hm (show (y, q) ∈ s from ⟨hy, hr.2⟩); dsimp [F] at H
    simp only [x, v, inner_add_left, inner_add_right, inner_sub_left, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm q y, real_inner_comm q p, real_inner_comm y p] at H ⊢; linarith
  · have H := hm (show (p, y) ∈ s from ⟨hr.1, hy⟩); dsimp [F] at H
    simp only [x, v, inner_add_left, inner_add_right, inner_sub_left, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm y q] at H ⊢; linarith
