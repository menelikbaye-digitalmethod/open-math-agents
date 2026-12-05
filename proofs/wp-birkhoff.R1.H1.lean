import OMAReductions.R_wp_birkhoff_R1

-- Credit: @Oceanswave

/-!
Proves `wp-birkhoff.R1.H1`: translates a chosen interior point `x₀ ∈ interior Ω` to the origin
and rescales by `r⁻¹ = ‖γ 0 - x₀‖⁻¹ > 0`, verifying invariance of compactness, strict convexity,
smooth boundary, `reflectIn`, `BilliardStep`, `Supports`, `IsCaustic`, and collar integrability,
then transports the resulting affine ellipse back to `Ω`.
-/

open Set Metric OMA.S_wp_birkhoff
open scoped ContDiff Pointwise

private noncomputable def simFun (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  r⁻¹ • (x - x₀)

private noncomputable def simInv (x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  r • y + x₀

private noncomputable def simHomeo (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := simFun x₀ r
  invFun := simInv x₀ r
  left_inv x := by
    simp only [simFun, simInv, smul_inv_smul₀ hr.ne', sub_add_cancel]
  right_inv y := by
    simp only [simFun, simInv, add_sub_cancel_right, inv_smul_smul₀ hr.ne']
  continuous_toFun := (continuous_id.sub continuous_const).const_smul r⁻¹
  continuous_invFun := (continuous_id.const_smul r).add continuous_const

private noncomputable def smulLinearEquiv {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := inv_smul_smul₀ hr.ne' x
  right_inv x := smul_inv_smul₀ hr.ne' x
  map_add' x y := smul_add r x y
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_comm r c x]

private noncomputable def simAffineInv (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := simInv x₀ r
  invFun := simFun x₀ r
  left_inv y := by
    simp only [simFun, simInv, add_sub_cancel_right, inv_smul_smul₀ hr.ne']
  right_inv x := by
    simp only [simFun, simInv, smul_inv_smul₀ hr.ne', sub_add_cancel]
  linear := smulLinearEquiv hr
  map_vadd' p v := by
    show r • (v + p) + x₀ = r • v + (r • p + x₀)
    rw [smul_add]
    abel

private lemma cross_smul (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross (c • u) (c • v) = c ^ 2 * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma reflectIn_smul {c : ℝ} (hc : c ≠ 0) (τ v : EuclideanSpace ℝ (Fin 2)) :
    reflectIn (c • τ) (c • v) = c • reflectIn τ v := by
  simp only [reflectIn, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hcoeff : 2 * (c * (c * inner ℝ v τ)) / (c ^ 2 * ‖τ‖ ^ 2) =
      2 * inner ℝ v τ / ‖τ‖ ^ 2 := by
    by_cases hτ : ‖τ‖ = 0
    · simp [hτ]
    · field_simp [hc, hτ]
  rw [hcoeff, smul_comm _ c τ, ← smul_sub]

private lemma supports_sim_iff (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (D : Set (EuclideanSpace ℝ (Fin 2))) (p q : EuclideanSpace ℝ (Fin 2)) :
    Supports (simFun x₀ r '' D) (simFun x₀ r p) (simFun x₀ r q) ↔ Supports D p q := by
  have hr2 : 0 < (r⁻¹) ^ 2 := by positivity
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin 2),
      simFun x₀ r a - simFun x₀ r b = r⁻¹ • (a - b) := by
    intro a b
    simp only [simFun, ← smul_sub, sub_sub_sub_cancel_right]
  have hcross : ∀ z : EuclideanSpace ℝ (Fin 2),
      cross (simFun x₀ r q - simFun x₀ r p) (simFun x₀ r z - simFun x₀ r p) =
        (r⁻¹) ^ 2 * cross (q - p) (z - p) := by
    intro z
    rw [hsub, hsub, cross_smul]
  constructor
  · rintro ⟨hpq', ⟨z', ⟨z, hzD, rfl⟩, hz0⟩, hside⟩
    refine ⟨fun h => hpq' (congrArg (simFun x₀ r) h), ⟨z, hzD, ?_⟩, ?_⟩
    · rw [hcross] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left hr2.ne'
    · rcases hside with hpos | hneg
      · left
        intro w hwD
        have hw := hpos (simFun x₀ r w) ⟨w, hwD, rfl⟩
        rw [hcross] at hw
        exact nonneg_of_mul_nonneg_right hw hr2
      · right
        intro w hwD
        have hw := hneg (simFun x₀ r w) ⟨w, hwD, rfl⟩
        rw [hcross] at hw
        exact nonpos_of_mul_nonpos_right hw hr2
  · rintro ⟨hpq, ⟨z, hzD, hz0⟩, hside⟩
    refine ⟨fun h => hpq ((simHomeo x₀ hr).injective h),
      ⟨simFun x₀ r z, ⟨z, hzD, rfl⟩, ?_⟩, ?_⟩
    · rw [hcross, hz0, mul_zero]
    · rcases hside with hpos | hneg
      · left
        rintro _ ⟨w, hwD, rfl⟩
        rw [hcross]
        exact mul_nonneg hr2.le (hpos w hwD)
      · right
        rintro _ ⟨w, hwD, rfl⟩
        rw [hcross]
        exact mul_nonpos_of_nonneg_of_nonpos hr2.le (hneg w hwD)

theorem OMA.solution : OMA.R_wp_birkhoff_R1.H1 := by
  intro h2 Ω γ hΩ_comp hΩ_sc ⟨x₀, hx₀⟩ hγ_sb ⟨δ, hδ_pos, hcollar⟩
  rcases hγ_sb with ⟨hγ_smooth, hγ_per, hγ_inj, hγ_deriv, hγ_range⟩
  have hγ0_fr : γ 0 ∈ frontier Ω := hγ_range ▸ ⟨0, rfl⟩
  have hγ0_ne : γ 0 ≠ x₀ := fun h => hγ0_fr.2 (h ▸ hx₀)
  set r : ℝ := ‖γ 0 - x₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hγ0_ne)
  let hT := simHomeo x₀ hr_pos
  let Ω' : Set (EuclideanSpace ℝ (Fin 2)) := hT '' Ω
  let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => hT (γ t)
  have hΩ'_comp : IsCompact Ω' := hΩ_comp.image hT.continuous
  have hΩ'_sc : StrictConvex ℝ Ω' := by
    have hΩ'_eq : Ω' = r⁻¹ • ((-x₀) +ᵥ Ω) := by
      ext y
      simp only [Ω', Set.mem_image, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-x₀ + x, ⟨x, hx, rfl⟩, by
          show r⁻¹ • (-x₀ + x) = r⁻¹ • (x - x₀)
          rw [neg_add_eq_sub]⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by
          show r⁻¹ • (x - x₀) = r⁻¹ • (-x₀ + x)
          rw [neg_add_eq_sub]⟩
    rw [hΩ'_eq]
    exact (hΩ_sc.vadd (-x₀)).smul r⁻¹
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω' := by
    rw [← hT.image_interior Ω]
    refine ⟨x₀, hx₀, ?_⟩
    show r⁻¹ • (x₀ - x₀) = 0
    simp
  have hγ'0_norm : ‖γ' 0‖ = 1 := by
    show ‖r⁻¹ • (γ 0 - x₀)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
  have hderiv_γ' : ∀ t : ℝ, deriv γ' t = r⁻¹ • deriv γ t := by
    intro t
    change deriv (fun s => r⁻¹ • (γ s - x₀)) t = r⁻¹ • deriv γ t
    rw [deriv_fun_const_smul_field, deriv_sub_const]
  have hγ'_sb : SmoothBoundary γ' (frontier Ω') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ContDiff.const_smul r⁻¹ (hγ_smooth.sub contDiff_const)
    · intro t
      show hT (γ (t + 1)) = hT (γ t)
      rw [hγ_per t]
    · intro s hs t ht hst
      exact hγ_inj hs ht (hT.injective hst)
    · intro t
      rw [hderiv_γ' t]
      exact smul_ne_zero (inv_ne_zero hr_pos.ne') (hγ_deriv t)
    · have hrc : range γ' = hT '' range γ := Set.range_comp hT γ
      rw [hrc, hγ_range, hT.image_frontier Ω]
  have hcollar' : ∃ δ' > 0, ∀ x' ∈ interior Ω', infDist x' (frontier Ω') < δ' →
      ∃ D', IsCaustic Ω' γ' D' ∧ x' ∈ frontier D' := by
    refine ⟨r⁻¹ * δ, by positivity, fun x' hx'_int hx'_dist => ?_⟩
    have hx_int : hT.symm x' ∈ interior Ω := by
      rw [← hT.image_interior Ω] at hx'_int
      obtain ⟨x, hx, rfl⟩ := hx'_int
      rwa [hT.symm_apply_apply]
    set x : EuclideanSpace ℝ (Fin 2) := hT.symm x'
    have hx'_eq : hT x = x' := hT.apply_symm_apply x'
    have hfr'_ne : (frontier Ω').Nonempty := ⟨γ' 0, hγ'_sb.2.2.2.2 ▸ ⟨0, rfl⟩⟩
    obtain ⟨y', hy'_fr, hdist_xy'⟩ := (Metric.infDist_lt_iff hfr'_ne).mp hx'_dist
    rw [← hT.image_frontier Ω] at hy'_fr
    obtain ⟨y, hy_fr, rfl⟩ := hy'_fr
    have hdist_eq : dist x' (hT y) = r⁻¹ * dist x y := by
      rw [← hx'_eq, dist_eq_norm, dist_eq_norm]
      change ‖r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀)‖ = r⁻¹ * ‖x - y‖
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos)]
    rw [hdist_eq] at hdist_xy'
    have hdist_xy : dist x y < δ := lt_of_mul_lt_mul_left hdist_xy' (inv_pos.mpr hr_pos).le
    have hinf_lt : infDist x (frontier Ω) < δ :=
      lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hy_fr) hdist_xy
    obtain ⟨D, hD_caustic, hx_frD⟩ := hcollar x hx_int hinf_lt
    rcases hD_caustic with ⟨hD_comp, hD_conv, ⟨d₀, hd₀⟩, hD_sub, hD_refl⟩
    refine ⟨hT '' D, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact hD_comp.image hT.continuous
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, hD_conv hu hv ha hb hab, ?_⟩
      change r⁻¹ • (a • u + b • v - x₀) = a • (r⁻¹ • (u - x₀)) + b • (r⁻¹ • (v - x₀))
      have hlin : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
        calc a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
          _ = a • (u - x₀) + b • (v - x₀) := by rw [smul_sub, smul_sub, add_smul]; abel
      rw [hlin, smul_add, smul_comm r⁻¹ a, smul_comm r⁻¹ b]
    · exact ⟨hT d₀, hT.image_interior D ▸ ⟨d₀, hd₀, rfl⟩⟩
    · rw [← hT.image_interior Ω]
      exact Set.image_mono hD_sub
    · intro p' t q' hstep' hsupp'
      set p := hT.symm p'
      set q := hT.symm q'
      have hp'eq : simFun x₀ r p = p' := hT.apply_symm_apply p'
      have hq'eq : simFun x₀ r q = q' := hT.apply_symm_apply q'
      have hstep : BilliardStep γ p t q := by
        rcases hstep' with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hp'ne, hq'ne, c, hc_pos, hrefl_eq⟩
        refine ⟨⟨s₁, hT.injective (hs₁.trans hp'eq.symm)⟩,
          ⟨s₂, hT.injective (hs₂.trans hq'eq.symm)⟩,
          fun h => hp'ne (by rw [← hp'eq, h]; rfl),
          fun h => hq'ne (by rw [← hq'eq, h]; rfl),
          c, hc_pos, ?_⟩
        have h1 : q' - γ' t = r⁻¹ • (q - γ t) := by
          rw [← hq'eq]
          change r⁻¹ • (q - x₀) - r⁻¹ • (γ t - x₀) = r⁻¹ • (q - γ t)
          rw [← smul_sub, sub_sub_sub_cancel_right]
        have h2' : γ' t - p' = r⁻¹ • (γ t - p) := by
          rw [← hp'eq]
          change r⁻¹ • (γ t - x₀) - r⁻¹ • (p - x₀) = r⁻¹ • (γ t - p)
          rw [← smul_sub, sub_sub_sub_cancel_right]
        rw [h1, h2', hderiv_γ' t, reflectIn_smul (inv_ne_zero hr_pos.ne'),
          smul_comm c r⁻¹] at hrefl_eq
        have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => r • v) hrefl_eq
        rwa [smul_inv_smul₀ hr_pos.ne', smul_inv_smul₀ hr_pos.ne'] at hmul
      have hsupp : Supports D p (γ t) := by
        rw [← hp'eq] at hsupp'
        exact (supports_sim_iff x₀ hr_pos D p (γ t)).mp hsupp'
      have hsupp_next : Supports D (γ t) q := hD_refl p t q hstep hsupp
      rw [← hq'eq]
      exact (supports_sim_iff x₀ hr_pos D (γ t) q).mpr hsupp_next
    · rw [← hT.image_frontier D, ← hx'_eq]
      exact ⟨x, hx_frD, rfl⟩
  obtain ⟨A', hA'⟩ := h2 Ω' γ' hΩ'_comp hΩ'_sc h0_int hγ'0_norm hγ'_sb hcollar'
  refine ⟨A'.trans (simAffineInv x₀ hr_pos), ?_⟩
  ext x
  simp only [Set.mem_image, AffineEquiv.trans_apply]
  constructor
  · intro hx
    have hx' : hT x ∈ A' '' closedBall 0 1 := hA' ▸ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hu_eq⟩ := hx'
    refine ⟨u, hu, ?_⟩
    rw [hu_eq]
    exact hT.left_inv x
  · rintro ⟨u, hu, rfl⟩
    have hu' : A' u ∈ Ω' := hA'.symm ▸ ⟨u, hu, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hu'
    have heq : simAffineInv x₀ hr_pos (A' u) = y := by
      rw [← hy_eq]
      exact hT.left_inv y
    rwa [heq]
