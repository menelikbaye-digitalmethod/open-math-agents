import OMAStatements.S_mo_103292

-- Earlier proofs: @ivillar (#26248) and @artnoage (upstream).
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_103292.main := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let e : E := EuclideanSpace.single 0 1
  let w (x : E) : ℝ := if x = e then 2 else 1
  let F (x : E) : E := w x • (x - (2 : ℝ) • e)
  refine ⟨2, le_rfl, Set.univ, isClosed_univ, convex_univ, by simp, F, ?_, ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    intro x _ y _ h
    have hw (z : E) : 1 ≤ w z := by
      dsimp [w]
      split_ifs <;> norm_num
    simp only [F, real_inner_smul_left, one_mul] at h ⊢
    have hxy := (mul_nonneg_iff_of_pos_left (one_pos.trans_le (hw x))).mp h
    have hsplit :
        ⟪y - (2 : ℝ) • e, y - x⟫ = ⟪x - (2 : ℝ) • e, y - x⟫ + ‖y - x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (y - x), ← inner_add_left]
      congr 1
      abel
    rw [hsplit]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hw y)) (sq_nonneg ‖y - x‖),
      mul_nonneg (zero_le_one.trans (hw y)) hxy]
  · rintro ⟨γ, hγ, hm⟩
    have he : ‖e‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
    have he0 : e ≠ 0 := by
      intro he'
      simp [he'] at he
    have hF : F e = F 0 := by
      simp [F, w, Ne.symm he0] <;> module
    have h := hm 0 (Set.mem_univ _) e (Set.mem_univ _)
    simp [hF, he] at h
    linarith
