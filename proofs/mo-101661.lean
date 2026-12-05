import OMAStatements.S_mo_101661

open Real Filter Topology

private lemma strongConvexOn_first_order {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ m f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x + inner ℝ (gradient f x) (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x + s • (y - x)
  have hγ : HasDerivAt γ (y - x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun s ↦ f (γ s)) (inner ℝ (gradient f x) (y - x)) 0 := by
    have h1 : HasFDerivAt f (fderiv ℝ f (γ 0)) (γ 0) := (hf_diff (γ 0)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt 0 hγ
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0] at h2
    rwa [← inner_gradient_left] at h2
  have htend_lhs :
      Tendsto (fun s : ℝ ↦ (f (γ s) - f x) / s) (𝓝[>] 0)
        (𝓝 (inner ℝ (gradient f x) (y - x))) := by
    have h := hcomp.tendsto_slope_zero_right
    simpa [γ, slope_def_field, div_eq_inv_mul] using h
  have htend_rhs :
      Tendsto (fun s : ℝ ↦ f y - f x - (1 - s) * (m / 2 * ‖x - y‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (f y - f x - m / 2 * ‖x - y‖ ^ 2)) := by
    have hcont : Continuous (fun s : ℝ ↦ f y - f x - (1 - s) * (m / 2 * ‖x - y‖ ^ 2)) :=
      continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
    have h0 : Tendsto (fun s : ℝ ↦ f y - f x - (1 - s) * (m / 2 * ‖x - y‖ ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (f y - f x - (1 - 0) * (m / 2 * ‖x - y‖ ^ 2))) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using h0
  have hle :
      (fun s : ℝ ↦ (f (γ s) - f x) / s) ≤ᶠ[𝓝[>] 0]
        (fun s : ℝ ↦ f y - f x - (1 - s) * (m / 2 * ‖x - y‖ ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    have hcomb : (1 - s) • x + s • y = γ s := by
      simp [γ, sub_smul, smul_sub]
      abel
    have hsc := hf_sc.2 (Set.mem_univ x) (Set.mem_univ y) hs1 hs0.le (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hsc
    rw [div_le_iff₀ hs0]
    nlinarith
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs hle
  rw [norm_sub_rev] at hlim
  linarith

private lemma convexOn_first_order {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ Set.univ g)
    (x y : EuclideanSpace ℝ (Fin n)) :
    g x + inner ℝ (gradient g x) (y - x) ≤ g y := by
  have h := strongConvexOn_first_order hg_diff (strongConvexOn_zero.mpr hg_conv) x y
  linarith

private lemma penalized_lower_bound {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    {xs : EuclideanSpace ℝ (Fin n)}
    (hμ : 0 < μ)
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf_sc : StrongConvexOn Set.univ μ f)
    (hg_min : ∀ y, g xs ≤ g y)
    (hf_min : ∀ y, (∀ w, g y ≤ g w) → f xs ≤ f y)
    {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ z : EuclideanSpace ℝ (Fin n),
      -η ≤ t * (g z - g xs) + (f z - f xs) := by
  let C : ℝ := ‖gradient f xs‖
  let M : ℝ := C ^ 2 / (2 * μ)
  let R : ℝ := 2 * C / μ + 1
  have hC : 0 ≤ C := norm_nonneg _
  have hM : 0 ≤ M := by positivity
  have hR : 0 ≤ R := by positivity
  have hf_quad : ∀ z, f xs - C * ‖z - xs‖ + μ / 2 * ‖z - xs‖ ^ 2 ≤ f z := by
    intro z
    have h1 := strongConvexOn_first_order hf_diff hf_sc xs z
    have h2 : -C * ‖z - xs‖ ≤ inner ℝ (gradient f xs) (z - xs) := by
      have hcs := abs_real_inner_le_norm (gradient f xs) (z - xs)
      linarith [neg_le_of_abs_le hcs]
    linarith
  have hf_lb : ∀ z, -M ≤ f z - f xs := by
    intro z
    have h1 := hf_quad z
    have hsq : 0 ≤ μ / 2 * (‖z - xs‖ - C / μ) ^ 2 := by positivity
    have hne : μ ≠ 0 := hμ.ne'
    have hid : μ / 2 * (‖z - xs‖ - C / μ) ^ 2 =
        μ / 2 * ‖z - xs‖ ^ 2 - C * ‖z - xs‖ + M := by
      simp only [M]
      field_simp [hne]
      ring
    linarith
  have hf_out : ∀ z, R < ‖z - xs‖ → f xs < f z := by
    intro z hz
    have h1 := hf_quad z
    have hpos : 0 < ‖z - xs‖ := lt_of_le_of_lt hR hz
    have h2 : C < μ / 2 * ‖z - xs‖ := by
      have h3 : 2 * C / μ < ‖z - xs‖ := by linarith
      have h4 : 2 * C < ‖z - xs‖ * μ := (div_lt_iff₀ hμ).mp h3
      linarith
    have h3 : 0 < ‖z - xs‖ * (μ / 2 * ‖z - xs‖ - C) := mul_pos hpos (sub_pos.mpr h2)
    nlinarith
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall xs R ∩ {z | f z ≤ f xs - η}
  have hK_comp : IsCompact K :=
    (isCompact_closedBall xs R).inter_right (isClosed_le hf_diff.continuous continuous_const)
  by_cases hK : K.Nonempty
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hK hg_diff.continuous.continuousOn
    have hg_pos : 0 < g z₀ - g xs := by
      by_contra hle
      have hle' : g z₀ - g xs ≤ 0 := not_lt.mp hle
      have hz₀_gmin : ∀ w, g z₀ ≤ g w := fun w ↦ le_trans (by linarith) (hg_min w)
      have hf_ge : f xs ≤ f z₀ := hf_min z₀ hz₀_gmin
      have hf_le : f z₀ ≤ f xs - η := hz₀K.2
      linarith
    refine ⟨max 1 (M / (g z₀ - g xs)), le_max_left _ _, fun t ht z ↦ ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have htM : M / (g z₀ - g xs) ≤ t := le_trans (le_max_right _ _) ht
    by_cases hzK : z ∈ K
    · have hgz : g z₀ - g xs ≤ g z - g xs :=
        sub_le_sub_right (isMinOn_iff.mp hz₀_min z hzK) (g xs)
      have htm : M ≤ t * (g z₀ - g xs) := (div_le_iff₀ hg_pos).mp htM
      have htg : t * (g z₀ - g xs) ≤ t * (g z - g xs) :=
        mul_le_mul_of_nonneg_left hgz (by linarith)
      linarith [hf_lb z]
    · have hfg : -η ≤ f z - f xs := by
        by_cases hball : z ∈ Metric.closedBall xs R
        · have : ¬ (f z ≤ f xs - η) := fun h ↦ hzK ⟨hball, h⟩
          linarith
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hball
          linarith [hf_out z hball]
      have htg : 0 ≤ t * (g z - g xs) := mul_nonneg (by linarith) (sub_nonneg.mpr (hg_min z))
      linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    refine ⟨1, le_refl 1, fun t ht z ↦ ?_⟩
    have hfg : -η ≤ f z - f xs := by
      by_cases hball : z ∈ Metric.closedBall xs R
      · have : ¬ (f z ≤ f xs - η) := fun h ↦ by
          have hmem : z ∈ K := ⟨hball, h⟩
          rw [hK] at hmem
          exact hmem
        linarith
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hball
        linarith [hf_out z hball]
    have htg : 0 ≤ t * (g z - g xs) := mul_nonneg (by linarith) (sub_nonneg.mpr (hg_min z))
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_101661.main := by
  intro n f g μ x xs hμ hf_diff hg_diff hf_sc hg_conv hg_min hf_min hx
  let u : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x t - xs‖ ^ 2
  have hu_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt u (inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t := by
    intro t ht
    have hv : HasDerivAt (fun s ↦ x s - xs)
        (-((1 / t) • gradient f (x t)) - gradient g (x t)) t :=
      (hx t ht).sub_const xs
    have hsq : HasDerivAt (fun s ↦ inner ℝ (x s - xs) (x s - xs))
        (inner ℝ (x t - xs) (-((1 / t) • gradient f (x t)) - gradient g (x t)) +
         inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t :=
      HasDerivAt.inner ℝ hv hv
    have hsq' : HasDerivAt (fun s ↦ ‖x s - xs‖ ^ 2)
        (2 * inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t := by
      have heq : (fun s ↦ inner ℝ (x s - xs) (x s - xs)) = (fun s ↦ ‖x s - xs‖ ^ 2) := by
        funext s
        exact real_inner_self_eq_norm_sq (x s - xs)
      rw [heq] at hsq
      convert hsq using 1
      rw [real_inner_comm (x t - xs)]
      ring
    have hhalf : HasDerivAt u
        ((1 / 2 : ℝ) * (2 * inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs))) t :=
      hsq'.const_mul (1 / 2 : ℝ)
    convert hhalf using 1
    ring
  have hu_ineq : ∀ t : ℝ, 0 < t →
      inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs) ≤
        (g xs - g (x t)) + (1 / t) * (f xs - f (x t)) - (μ / t) * u t := by
    intro t ht
    have hf1 := strongConvexOn_first_order hf_diff hf_sc (x t) xs
    have hg1 := convexOn_first_order hg_diff hg_conv (x t) xs
    have hinv : 0 < 1 / t := one_div_pos.mpr ht
    have hf2 : (1 / t) * (f (x t) + inner ℝ (gradient f (x t)) (xs - x t) +
        μ / 2 * ‖xs - x t‖ ^ 2) ≤ (1 / t) * f xs :=
      mul_le_mul_of_nonneg_left hf1 hinv.le
    have hinner :
        inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs) =
        (1 / t) * inner ℝ (gradient f (x t)) (xs - x t) +
          inner ℝ (gradient g (x t)) (xs - x t) := by
      have hneg : x t - xs = -(xs - x t) := by abel
      rw [hneg, inner_neg_right, inner_sub_left, inner_neg_left, inner_smul_left]
      simp only [conj_trivial]
      ring
    rw [hinner, norm_sub_rev] at *
    simp only [u]
    have hμt : (1 / t) * (μ / 2 * ‖x t - xs‖ ^ 2) = (μ / t) * (1 / 2 * ‖x t - xs‖ ^ 2) := by ring
    linarith
  rw [Metric.tendsto_atTop]
  intro r hr
  let ε : ℝ := r ^ 2 / 4
  have hε : 0 < ε := by positivity
  let η : ℝ := μ * ε / 2
  have hη : 0 < η := by positivity
  obtain ⟨T, hT1, hT⟩ := penalized_lower_bound hμ hf_diff hg_diff hf_sc hg_min hf_min hη
  have hTpos : 0 < T := by linarith
  let w : ℝ → ℝ := fun t ↦ t ^ μ * (u t - ε / 2)
  have hw_deriv : ∀ t : ℝ, T ≤ t →
      HasDerivAt w
        (μ * t ^ (μ - 1) * (u t - ε / 2) +
          t ^ μ * inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hTpos ht
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ μ) (μ * t ^ (μ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    have hu' : HasDerivAt (fun s ↦ u s - ε / 2)
        (inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs)) t :=
      (hu_deriv t htpos).sub_const (ε / 2)
    exact hrpow.mul hu'
  have hw_anti : AntitoneOn w (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hw_deriv t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have htpos : 0 < t := lt_of_lt_of_le hTpos ht.le
      rw [(hw_deriv t ht.le).deriv]
      have h1 := hu_ineq t htpos
      have h2 := hT t ht.le (x t)
      have h3 : (g xs - g (x t)) + (1 / t) * (f xs - f (x t)) ≤ η / t := by
        have h4 : t * ((g xs - g (x t)) + (1 / t) * (f xs - f (x t))) ≤ η := by
          have hne : t ≠ 0 := htpos.ne'
          have hid : t * ((g xs - g (x t)) + (1 / t) * (f xs - f (x t))) =
              -(t * (g (x t) - g xs) + (f (x t) - f xs)) := by
            field_simp [hne]
            ring
          linarith
        exact (le_div_iff₀ htpos).mpr (by linarith)
      have hrpow_pos : 0 < t ^ μ := Real.rpow_pos_of_pos htpos μ
      have hrpow_sub : t ^ (μ - 1) = t ^ μ / t := Real.rpow_sub_one htpos.ne' μ
      rw [hrpow_sub]
      have hcomb :
          μ * (t ^ μ / t) * (u t - ε / 2) +
            t ^ μ * inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs) ≤
          t ^ μ * (η / t - μ / t * (ε / 2)) := by
        have hstep :
            inner ℝ (-((1 / t) • gradient f (x t)) - gradient g (x t)) (x t - xs) ≤
            η / t - (μ / t) * u t := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep hrpow_pos.le
        have hne : t ≠ 0 := htpos.ne'
        have halg : μ * (t ^ μ / t) * (u t - ε / 2) + t ^ μ * (η / t - (μ / t) * u t) =
            t ^ μ * (η / t - μ / t * (ε / 2)) := by
          field_simp [hne]
          ring
        linarith
      have hzero : η / t - μ / t * (ε / 2) = 0 := by
        simp only [η]
        have hne : t ≠ 0 := htpos.ne'
        field_simp [hne]
        ring
      rw [hzero, mul_zero] at hcomb
      exact hcomb
  have htend_zero : Tendsto (fun t : ℝ ↦ (T ^ μ * u T) / t ^ μ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hμ)
  have hev : ∀ᶠ t in atTop, (T ^ μ * u T) / t ^ μ ≤ ε / 2 := by
    have hmem : Set.Iic (ε / 2) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by positivity)
    exact htend_zero.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T', hT'⟩ := hev
  refine ⟨max T T', fun t ht ↦ ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htT' : T' ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le hTpos htT
  have hw_le : w t ≤ w T := hw_anti (Set.self_mem_Ici) htT htT
  have hTrpow : 0 < T ^ μ := Real.rpow_pos_of_pos hTpos μ
  have htrpow : 0 < t ^ μ := Real.rpow_pos_of_pos htpos μ
  have hwT_le : w T ≤ T ^ μ * u T := by
    simp only [w]
    nlinarith
  have hu_le : u t - ε / 2 ≤ (T ^ μ * u T) / t ^ μ := by
    rw [le_div_iff₀ htrpow]
    have : w t ≤ T ^ μ * u T := le_trans hw_le hwT_le
    simpa [w, mul_comm] using this
  have hu_eps : u t ≤ ε := by linarith [hT' t htT']
  have hnorm_sq : ‖x t - xs‖ ^ 2 < r ^ 2 := by
    simp only [u, ε] at hu_eps
    nlinarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x t - xs)]
