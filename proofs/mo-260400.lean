import OMAStatements.S_mo_260400
open scoped InnerProductSpace
open Filter Topology OMA.S_mo_260400

theorem l2_inner_star (y w : (lp (fun _ : ℕ => ℂ) 2)) : ⟪y, star w⟫_ℂ = ⟪w, star y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  simp only [lp.star_apply, RCLike.inner_apply]
  simp [mul_comm]

theorem l2_star_single (n : ℕ) :
    star (lp.single 2 n (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2)) = lp.single 2 n 1 := by
  apply lp.ext
  funext i
  rw [lp.star_apply, lp.single_apply]
  by_cases h : i = n
  · subst h
    simp
  · simp [h]

theorem l2_inner_single_self :
    ⟪(lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2)), lp.single 2 0 (1 : ℂ)⟫_ℂ = 1 := by
  rw [lp.inner_single_left, lp.single_apply]
  simp

noncomputable def rowMap : ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) →ₗ[ℂ] ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) where
  toFun T := (innerSL ℂ (lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))).smulRight
    (star (ContinuousLinearMap.adjoint T (lp.single 2 0 (1 : ℂ))))
  map_add' S T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_add, star_add, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.add_apply, smul_add]
  map_smul' c T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [map_smulₛₗ, star_smul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, RingHom.id_apply]
    rw [smul_comm]
    simp

theorem rowMap_apply (T : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) (x : (lp (fun _ : ℕ => ℂ) 2)) :
    rowMap T x = ⟪(lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2)), x⟫_ℂ •
      star (ContinuousLinearMap.adjoint T (lp.single 2 0 (1 : ℂ))) := rfl

theorem induced_coord_cont {X ι : Type} (F : X → ι → ℂ) (Φ : X → X) (c : ι → ℂ) (q : ι → ι)
    (h : ∀ T p, F (Φ T) p = c p * F T (q p)) :
    @Continuous X X (TopologicalSpace.induced F Pi.topologicalSpace)
      (TopologicalSpace.induced F Pi.topologicalSpace) Φ := by
  let _ : TopologicalSpace X := TopologicalSpace.induced F Pi.topologicalSpace
  refine continuous_induced_rng.2 (continuous_pi fun p => ?_)
  have e : (fun T => (F ∘ Φ) T p) = fun T => c p * F T (q p) := funext fun T => h T p
  rw [e]
  exact continuous_const.mul ((continuous_apply (q p)).comp continuous_induced_dom)

theorem induced_tendsto {X ι E : Type} [TopologicalSpace E] (F : X → ι → E) (u : ℕ → X) (a : X) :
    Tendsto u atTop (@nhds X (TopologicalSpace.induced F Pi.topologicalSpace) a) ↔
      ∀ i, Tendsto (fun n => F (u n) i) atTop (𝓝 (F a i)) := by
  let _ : TopologicalSpace X := TopologicalSpace.induced F Pi.topologicalSpace
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  rfl

theorem induced_seq_cont {X ι E : Type} [TopologicalSpace E] (F : X → ι → E) (Φ : X → X)
    (hc : @Continuous X X (TopologicalSpace.induced F Pi.topologicalSpace)
      (TopologicalSpace.induced F Pi.topologicalSpace) Φ) (u : ℕ → X) (a : X)
    (hu : ∀ i, Tendsto (fun n => F (u n) i) atTop (𝓝 (F a i))) :
    ∀ i, Tendsto (fun n => F (Φ (u n)) i) atTop (𝓝 (F (Φ a) i)) := by
  have h1 := (induced_tendsto F u a).2 hu
  exact (induced_tendsto F (fun n => Φ (u n)) (Φ a)).1
    ((@Continuous.tendsto X X (TopologicalSpace.induced F Pi.topologicalSpace)
      (TopologicalSpace.induced F Pi.topologicalSpace) Φ hc a).comp h1)

theorem rowMap_wot : @Continuous _ _ (wot (lp (fun _ : ℕ => ℂ) 2)) (wot (lp (fun _ : ℕ => ℂ) 2)) rowMap := by
  refine induced_coord_cont (fun (T : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) (p : (lp (fun _ : ℕ => ℂ) 2) × (lp (fun _ : ℕ => ℂ) 2)) => ⟪p.1, T p.2⟫_ℂ) rowMap
    (fun p => ⟪(lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2)), p.2⟫_ℂ)
    (fun p => ((lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2)), star p.1)) ?_
  intro T p
  rw [rowMap_apply, inner_smul_right, l2_inner_star, ContinuousLinearMap.adjoint_inner_left]

theorem l2_coord_tendsto (x : (lp (fun _ : ℕ => ℂ) 2)) : Tendsto (fun n => (x : ℕ → ℂ) n) atTop (𝓝 0) := by
  have hs := (lp.memℓp x).summable (by norm_num)
  have h1 := hs.tendsto_atTop_zero
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h2.congr fun n => ?_
  simp [Real.sqrt_sq (norm_nonneg _)]

theorem adj_rank_one (n : ℕ) :
    ContinuousLinearMap.adjoint ((innerSL ℂ (lp.single 2 n (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))).smulRight
      (lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))) (lp.single 2 0 (1 : ℂ)) = lp.single 2 n (1 : ℂ) := by
  apply ext_inner_right ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_smul_right, l2_inner_single_self, mul_one]

theorem rowMap_not_sot : ¬ @Continuous _ _ (sot (lp (fun _ : ℕ => ℂ) 2)) (sot (lp (fun _ : ℕ => ℂ) 2)) rowMap := by
  intro hc
  have hT : ∀ x : (lp (fun _ : ℕ => ℂ) 2), Tendsto (fun n : ℕ => ((innerSL ℂ (lp.single 2 n (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))).smulRight
      (lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))) x) atTop (𝓝 ((0 : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) x)) := by
    intro x
    have h := (l2_coord_tendsto x).smul_const (lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))
    rw [zero_smul] at h
    refine h.congr fun n => ?_
    simp [lp.inner_single_left]
  have h2 := induced_seq_cont (fun (T : (lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) (x : (lp (fun _ : ℕ => ℂ) 2)) => T x) rowMap hc _ 0 hT
    (lp.single 2 0 (1 : ℂ))
  have h3 := h2.norm
  have h4 : ∀ n : ℕ, ‖rowMap ((innerSL ℂ (lp.single 2 n (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))).smulRight
      (lp.single 2 0 (1 : ℂ) : (lp (fun _ : ℕ => ℂ) 2))) (lp.single 2 0 (1 : ℂ))‖ = 1 := by
    intro n
    rw [rowMap_apply, adj_rank_one, l2_inner_single_self, one_smul, l2_star_single,
      lp.norm_single (by norm_num)]
    simp
  simp only [h4, map_zero] at h3
  have h6 := tendsto_nhds_unique h3 tendsto_const_nhds
  simp at h6

theorem OMA.solution : type_of% @OMA.S_mo_260400.main := by
  intro h
  exact rowMap_not_sot (h (lp (fun _ : ℕ => ℂ) 2) rowMap rowMap_wot)
