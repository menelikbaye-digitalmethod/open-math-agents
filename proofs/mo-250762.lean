import OMAStatements.S_mo_250762

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_250762.Proof

private lemma four_mul_cos_ge_pi_mul_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    Real.pi * Real.sin θ ≤ 4 * θ * Real.cos θ := by
  let φ : ℝ → ℝ := fun t => 4 * t * Real.cos t - Real.pi * Real.sin t
  let φ' : ℝ → ℝ := fun t => (4 - Real.pi) * Real.cos t - 4 * t * Real.sin t
  let φ'' : ℝ → ℝ := fun t => -(8 - Real.pi) * Real.sin t - 4 * t * Real.cos t
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1' : HasDerivAt (fun t => 4 * t * Real.cos t)
        (4 * Real.cos t + 4 * t * (-Real.sin t)) t := by
      have ht : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      exact ht.mul (Real.hasDerivAt_cos t)
    have h2' : HasDerivAt (fun t => Real.pi * Real.sin t) (Real.pi * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul Real.pi
    exact (h1'.sub h2').congr_deriv (by ring)
  have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have h1' : HasDerivAt (fun t => (4 - Real.pi) * Real.cos t)
        ((4 - Real.pi) * (-Real.sin t)) t :=
      (Real.hasDerivAt_cos t).const_mul (4 - Real.pi)
    have h2' : HasDerivAt (fun t => 4 * t * Real.sin t)
        (4 * Real.sin t + 4 * t * Real.cos t) t := by
      have ht : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      exact ht.mul (Real.hasDerivAt_sin t)
    exact (h1'.sub h2').congr_deriv (by ring)
  have hφ'_anti : AntitoneOn φ' (Set.Icc 0 (Real.pi / 4)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 4))
    · exact fun t _ => (hφ' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ' t).deriv]
      have hsin : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht.1) (by linarith [ht.2, Real.pi_pos])
      have hcos : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith [ht.1]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφpi : φ (Real.pi / 4) = 0 := by
    simp only [φ, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hφ_ge : 0 ≤ φ θ := by
    rcases eq_or_lt_of_le h0 with rfl | h0'
    · rw [hφ0]
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · rw [hφpi]
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ φ' h0'
      (fun t _ => (hφ t).continuousAt.continuousWithinAt) (fun t _ => hφ t)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ φ' h1'
      (fun t _ => (hφ t).continuousAt.continuousWithinAt) (fun t _ => hφ t)
    have hle : φ' c₂ ≤ φ' c₁ :=
      hφ'_anti ⟨le_of_lt hc₁.1, by linarith [hc₁.2, h1]⟩
        ⟨by linarith [hc₂.1, h0], le_of_lt hc₂.2⟩ (by linarith [hc₁.2, hc₂.1])
    rw [hslope₁, hslope₂, hφ0, hφpi] at hle
    have hd1 : 0 < θ - 0 := by linarith
    have hd2 : 0 < Real.pi / 4 - θ := by linarith
    rw [div_le_div_iff₀ hd2 hd1] at hle
    nlinarith [Real.pi_pos]
  linarith [hφ_ge]

private lemma arcsin_sub_ge_div_sqrt {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v < 1) :
    (v - u) / Real.sqrt (1 - u ^ 2) ≤ Real.arcsin v - Real.arcsin u := by
  have hderiv : ∀ t ∈ Set.Ioo u v,
      HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have h1 : t ≠ -1 := by linarith [ht.1, hu0]
    have h2 : t ≠ 1 := by linarith [ht.2, hv1]
    simpa [one_div] using Real.hasDerivAt_arcsin h1 h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
    (fun t => 1 / Real.sqrt (1 - t ^ 2)) huv
    (fun t _ => Real.continuous_arcsin.continuousAt.continuousWithinAt) hderiv
  have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2, hu0, hv1]
  have h1u : 1 - c ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hc.1, hu0]
  have hsqrt_le : Real.sqrt (1 - c ^ 2) ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_le_sqrt h1u
  have hsqrt_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1c
  have hinv : 1 / Real.sqrt (1 - u ^ 2) ≤ 1 / Real.sqrt (1 - c ^ 2) :=
    one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have hv_sub : 0 < v - u := by linarith
  have hmul : (v - u) * (1 / Real.sqrt (1 - u ^ 2)) ≤ (v - u) * (1 / Real.sqrt (1 - c ^ 2)) :=
    mul_le_mul_of_nonneg_left hinv (le_of_lt hv_sub)
  rw [hslope] at hmul
  have hcancel : (v - u) * ((Real.arcsin v - Real.arcsin u) / (v - u)) =
      Real.arcsin v - Real.arcsin u := mul_div_cancel₀ _ (ne_of_gt hv_sub)
  rw [hcancel] at hmul
  linarith [show (v - u) * (1 / Real.sqrt (1 - u ^ 2)) = (v - u) / Real.sqrt (1 - u ^ 2) by ring]

private lemma base_case_two {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Real.pi / 2 * y ≤
      Real.sqrt (2 - y ^ 2) *
        (Real.arcsin ((Real.sqrt (2 - y ^ 2) - y) / 2 + y) -
         Real.arcsin ((Real.sqrt (2 - y ^ 2) - y) / 2)) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set θ : ℝ := Real.arcsin (y / Real.sqrt 2)
  have hy_div_pos : 0 < y / Real.sqrt 2 := div_pos hy0 hsq2
  have hy_div_le : y / Real.sqrt 2 ≤ Real.sqrt 2 / 2 := by
    rw [div_le_div_iff₀ hsq2 (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hsq2_sq]
  have hy_div_le1 : y / Real.sqrt 2 ≤ 1 := by
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (le_of_lt hy_div_pos)
  have hθ1 : θ ≤ Real.pi / 4 := by
    have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    calc θ = Real.arcsin (y / Real.sqrt 2) := rfl
      _ ≤ Real.arcsin (Real.sin (Real.pi / 4)) := by
          apply Real.arcsin_le_arcsin
          linarith
      _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsinθ : Real.sin θ = y / Real.sqrt 2 :=
    Real.sin_arcsin (by linarith) hy_div_le1
  have hy_eq : y = Real.sqrt 2 * Real.sin θ := by
    rw [hsinθ, mul_div_cancel₀ _ (ne_of_gt hsq2)]
  have hcosθ : Real.cos θ = Real.sqrt (2 - y ^ 2) / Real.sqrt 2 := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (y / Real.sqrt 2) ^ 2 = (2 - y ^ 2) / 2 := by
      field_simp [ne_of_gt hsq2]
      rw [hsq2_sq]
      ring
    rw [h1, Real.sqrt_div (by nlinarith)]
  have hx_eq : Real.sqrt (2 - y ^ 2) = Real.sqrt 2 * Real.cos θ := by
    rw [hcosθ, mul_div_cancel₀ _ (ne_of_gt hsq2)]
  have hv_eq : (Real.sqrt (2 - y ^ 2) - y) / 2 + y = Real.sin (θ + Real.pi / 4) := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, hx_eq, hy_eq]
    ring_nf
  have hu_eq : (Real.sqrt (2 - y ^ 2) - y) / 2 = Real.sin (Real.pi / 4 - θ) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hx_eq, hy_eq]
    ring_nf
  have harcsin_v : Real.arcsin ((Real.sqrt (2 - y ^ 2) - y) / 2 + y) = θ + Real.pi / 4 := by
    rw [hv_eq]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have harcsin_u : Real.arcsin ((Real.sqrt (2 - y ^ 2) - y) / 2) = Real.pi / 4 - θ := by
    rw [hu_eq]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [harcsin_v, harcsin_u, hx_eq, hy_eq]
  have htrig := four_mul_cos_ge_pi_mul_sin hθ0 hθ1
  nlinarith [hsq2]

private lemma monotone_in_k {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    MonotoneOn (fun k : ℝ =>
      let X := Real.sqrt (k - (k - 1) * y ^ 2)
      X * (Real.arcsin ((X - y) / k + y) - Real.arcsin ((X - y) / k))) (Set.Ici 2) := by
  let X : ℝ → ℝ := fun k => Real.sqrt (k - (k - 1) * y ^ 2)
  let u : ℝ → ℝ := fun k => (X k - y) / k
  let v : ℝ → ℝ := fun k => u k + y
  let H : ℝ → ℝ := fun k => X k * (Real.arcsin (v k) - Real.arcsin (u k))
  have hdom : ∀ k ∈ Set.Ici (2 : ℝ),
      0 < k - (k - 1) * y ^ 2 ∧ 1 < X k ∧ 0 < u k ∧ u k < v k ∧ v k < 1 ∧
      Real.sqrt (1 - v k ^ 2) = Real.sqrt (k - 1) * u k := by
    intro k hk
    have hk2 : 2 ≤ k := hk
    have hy2 : y ^ 2 < 1 := by nlinarith
    have hrad : 1 < k - (k - 1) * y ^ 2 := by nlinarith [hy2]
    have hrad0 : 0 < k - (k - 1) * y ^ 2 := by linarith
    have hX1 : 1 < X k := by
      have : Real.sqrt 1 < Real.sqrt (k - (k - 1) * y ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) hrad
      simpa [X] using this
    have hXsq : X k ^ 2 = k - (k - 1) * y ^ 2 := Real.sq_sqrt (le_of_lt hrad0)
    have hu0 : 0 < u k := div_pos (by linarith) (by linarith)
    have huv : u k < v k := by dsimp [v]; linarith
    have hvid : v k ^ 2 + (k - 1) * u k ^ 2 = 1 := by
      have hk0 : k ≠ 0 := by linarith
      dsimp [v, u]
      field_simp [hk0]
      nlinarith [hXsq]
    have h1v : 1 - v k ^ 2 = (k - 1) * u k ^ 2 := by linarith
    have hv1 : v k < 1 := by
      have hsq : v k ^ 2 < 1 := by nlinarith
      nlinarith
    have hsqrtv : Real.sqrt (1 - v k ^ 2) = Real.sqrt (k - 1) * u k := by
      rw [h1v, Real.sqrt_mul (by linarith), Real.sqrt_sq (le_of_lt hu0)]
    exact ⟨hrad0, hX1, hu0, huv, hv1, hsqrtv⟩
  have hH_deriv : ∀ k ∈ Set.Ici (2 : ℝ),
      HasDerivAt H
        (u k / 2 * ((X k + y) / X k * (Real.arcsin (v k) - Real.arcsin (u k)) -
          1 / Real.sqrt (k - 1) + u k / Real.sqrt (1 - u k ^ 2))) k := by
    intro k hk
    have hk2 : 2 ≤ k := hk
    have hk0 : k ≠ 0 := by linarith
    obtain ⟨hrad0, hX1, hu0, huv, hv1, hsqrtv⟩ := hdom k hk
    have hX0 : X k ≠ 0 := by linarith
    have hXsq : X k ^ 2 = k - (k - 1) * y ^ 2 := Real.sq_sqrt (le_of_lt hrad0)
    have hrad_deriv : HasDerivAt (fun t : ℝ => t - (t - 1) * y ^ 2) (1 - y ^ 2) k := by
      have h1 := hasDerivAt_id k
      have h2 := ((hasDerivAt_id k).sub_const 1).mul_const (y ^ 2)
      exact (h1.sub h2).congr_deriv (by ring)
    have hX_deriv : HasDerivAt X ((1 - y ^ 2) / (2 * X k)) k := by
      have := (Real.hasDerivAt_sqrt (ne_of_gt hrad0)).comp k hrad_deriv
      exact this.congr_deriv (by dsimp [X]; ring)
    have hu_deriv : HasDerivAt u (-(u k ^ 2) / (2 * X k)) k := by
      have hnum : HasDerivAt (fun t => X t - y) ((1 - y ^ 2) / (2 * X k)) k :=
        hX_deriv.sub_const y
      have hq := hnum.div (hasDerivAt_id k) hk0
      refine hq.congr_deriv ?_
      dsimp [u]
      field_simp [hk0, hX0]
      nlinarith [hXsq]
    have hv_deriv : HasDerivAt v (-(u k ^ 2) / (2 * X k)) k :=
      hu_deriv.add_const y
    have hasin_v : HasDerivAt (fun t => Real.arcsin (v t))
        (1 / Real.sqrt (1 - v k ^ 2) * (-(u k ^ 2) / (2 * X k))) k := by
      have h1 := Real.hasDerivAt_arcsin (by linarith : v k ≠ -1) (by linarith : v k ≠ 1)
      exact (h1.comp k hv_deriv).congr_deriv (by rw [one_div])
    have hasin_u : HasDerivAt (fun t => Real.arcsin (u t))
        (1 / Real.sqrt (1 - u k ^ 2) * (-(u k ^ 2) / (2 * X k))) k := by
      have h1 := Real.hasDerivAt_arcsin (by linarith : u k ≠ -1) (by linarith : u k ≠ 1)
      exact (h1.comp k hu_deriv).congr_deriv (by rw [one_div])
    have hH' := hX_deriv.mul (hasin_v.sub hasin_u)
    refine hH'.congr_deriv ?_
    rw [hsqrtv]
    have hsqrt_k1 : Real.sqrt (k - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hsqrt_u : Real.sqrt (1 - u k ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by nlinarith))
    have h1y2 : 1 - y ^ 2 = u k * (X k + y) := by
      dsimp [u]
      field_simp [hk0]
      nlinarith [hXsq]
    have hu_ne : u k ≠ 0 := ne_of_gt hu0
    field_simp [hX0, hsqrt_k1, hsqrt_u, hu_ne]
    simp only [Pi.sub_apply]
    rw [h1y2]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
  · exact fun k hk => (hH_deriv k hk).continuousAt.continuousWithinAt
  · exact fun k hk => (hH_deriv k (interior_subset hk)).differentiableAt.differentiableWithinAt
  · intro k hk
    have hk' : k ∈ Set.Ici (2 : ℝ) := interior_subset hk
    have hk2 : 2 ≤ k := hk'
    obtain ⟨hrad0, hX1, hu0, huv, hv1, _⟩ := hdom k hk'
    rw [(hH_deriv k hk').deriv]
    have hXsq : X k ^ 2 = k - (k - 1) * y ^ 2 := Real.sq_sqrt (le_of_lt hrad0)
    have harcsin_lb : y / Real.sqrt (1 - u k ^ 2) ≤ Real.arcsin (v k) - Real.arcsin (u k) := by
      have h := arcsin_sub_ge_div_sqrt (le_of_lt hu0) huv hv1
      have : v k - u k = y := by dsimp [v]; ring
      rwa [this] at h
    have hcoeff_pos : 0 ≤ (X k + y) / X k := div_nonneg (by linarith) (by linarith)
    have hstep1 :
        (X k + y) / X k * (y / Real.sqrt (1 - u k ^ 2)) - 1 / Real.sqrt (k - 1) +
          u k / Real.sqrt (1 - u k ^ 2) ≤
        (X k + y) / X k * (Real.arcsin (v k) - Real.arcsin (u k)) - 1 / Real.sqrt (k - 1) +
          u k / Real.sqrt (1 - u k ^ 2) := by
      have := mul_le_mul_of_nonneg_left harcsin_lb hcoeff_pos
      linarith
    have hstep2 :
        0 ≤ (X k + y) / X k * (y / Real.sqrt (1 - u k ^ 2)) - 1 / Real.sqrt (k - 1) +
          u k / Real.sqrt (1 - u k ^ 2) := by
      have hsqrt_k1 : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_u : 0 < Real.sqrt (1 - u k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
      have hcomb :
          (X k + y) / X k * (y / Real.sqrt (1 - u k ^ 2)) - 1 / Real.sqrt (k - 1) +
            u k / Real.sqrt (1 - u k ^ 2) =
          (Real.sqrt (k - 1) * ((X k + y) * y / X k + u k) - Real.sqrt (1 - u k ^ 2)) /
            (Real.sqrt (1 - u k ^ 2) * Real.sqrt (k - 1)) := by
        field_simp [ne_of_gt hsqrt_k1, ne_of_gt hsqrt_u, show X k ≠ 0 by linarith]
        ring
      rw [hcomb]
      apply div_nonneg _ (mul_nonneg (le_of_lt hsqrt_u) (le_of_lt hsqrt_k1))
      rw [sub_nonneg]
      have hlhs_nonneg : 0 ≤ Real.sqrt (k - 1) * ((X k + y) * y / X k + u k) :=
        mul_nonneg (le_of_lt hsqrt_k1) (add_nonneg (div_nonneg (by nlinarith) (by linarith)) (le_of_lt hu0))
      rw [← Real.sqrt_sq hlhs_nonneg]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hX_ne : X k ≠ 0 := by linarith
      have hk_ne : k ≠ 0 := by linarith
      have hnum :
          (k - 1) * ((X k + y) * y / X k + u k) ^ 2 - (1 - u k ^ 2) =
          ((k - 1) * (k * y * (X k + y) + X k * (X k - y)) ^ 2 -
            X k ^ 2 * (k ^ 2 - (X k - y) ^ 2)) / (k ^ 2 * X k ^ 2) := by
        dsimp [u]
        field_simp [hX_ne, hk_ne]
      rw [← sub_nonneg, hnum]
      apply div_nonneg _ (by positivity)
      set s : ℝ := k - 2
      set t : ℝ := 1 - y ^ 2
      have hs : 0 ≤ s := by linarith
      have ht : 0 ≤ t := by nlinarith
      have hX2 : X k ^ 2 - (k - (k - 1) * y ^ 2) = 0 := by linarith [hXsq]
      have hpoly :
          (k - 1) * (k * y * (X k + y) + X k * (X k - y)) ^ 2 -
            X k ^ 2 * (k ^ 2 - (X k - y) ^ 2) =
          2 * k * y * X k * (s ^ 2 + s * y ^ 2 + 2 * s + y ^ 2) +
            k * y ^ 2 * (s ^ 3 * t + 2 * s ^ 2 * t + 2 * s ^ 2 + s * t + 5 * s + 4) := by
        linear_combination
          (k * (X k ^ 2 + 2 * X k * k * y - 4 * X k * y + k ^ 2 * y ^ 2 - 2 * k * y ^ 2 + 2 * y ^ 2)) * hX2
      rw [hpoly]
      have hX0 : 0 ≤ X k := by linarith
      have hk0' : 0 ≤ k := by linarith
      positivity
    exact mul_nonneg (by linarith) (le_trans hstep2 hstep1)

end OMA.S_mo_250762.Proof

theorem OMA.solution : type_of% @OMA.S_mo_250762.main := by
  intro K x y hK hrel hx1 hxK hy0 hy1
  unfold OMA.S_mo_250762.f
  rcases eq_or_lt_of_le hy0 with rfl | hy0'
  · simp
  rcases eq_or_lt_of_le hy1 with rfl | hy1'
  · have hx_eq : x = 1 := by nlinarith
    subst hx_eq
    simp [Real.arccos_zero, Real.arccos_one]
  have hk2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hXeq : Real.sqrt ((K : ℝ) - ((K : ℝ) - 1) * y ^ 2) = x := by
    have hsq : (K : ℝ) - ((K : ℝ) - 1) * y ^ 2 = x ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hmono := OMA.S_mo_250762.Proof.monotone_in_k hy0' hy1'
    (Set.mem_Ici.mpr (le_refl (2 : ℝ))) (Set.mem_Ici.mpr hk2) hk2
  have hbase := OMA.S_mo_250762.Proof.base_case_two hy0' hy1'
  have hbound : Real.pi / 2 * y ≤
      x * (Real.arcsin ((x - y) / (K : ℝ) + y) - Real.arcsin ((x - y) / (K : ℝ))) := by
    have h2 : (2 : ℝ) - ((2 : ℝ) - 1) * y ^ 2 = 2 - y ^ 2 := by ring
    dsimp only at hmono
    rw [h2, hXeq] at hmono
    exact le_trans hbase hmono
  have harccos_eq :
      Real.arccos ((x - y) / (K : ℝ)) - Real.arccos ((x - y) / (K : ℝ) + y) =
      Real.arcsin ((x - y) / (K : ℝ) + y) - Real.arcsin ((x - y) / (K : ℝ)) := by
    simp only [Real.arccos]
    ring
  have harccos_le : Real.arccos (1 - y ^ 2) ≤ Real.pi / 2 := by
    simp only [Real.arccos]
    have : 0 ≤ Real.arcsin (1 - y ^ 2) := Real.arcsin_nonneg.mpr (by nlinarith)
    linarith
  have hx_pos : 0 < x := by linarith
  have hdiv : y / x * (Real.pi / 2) ≤
      Real.arcsin ((x - y) / (K : ℝ) + y) - Real.arcsin ((x - y) / (K : ℝ)) := by
    rw [show y / x * (Real.pi / 2) = (Real.pi / 2 * y) / x by ring]
    exact (div_le_iff₀ hx_pos).mpr (by linarith)
  have hmul : y / x * Real.arccos (1 - y ^ 2) ≤ y / x * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left harccos_le (div_nonneg (le_of_lt hy0') (le_of_lt hx_pos))
  rw [harccos_eq]
  linarith
