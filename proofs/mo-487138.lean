import OMAStatements.S_mo_487138

open Filter MeasureTheory OMA.S_mo_487138
open scoped BigOperators InnerProductSpace Topology

section Helpers

private lemma bessel_fin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} {u : Fin m → H} (hu : Orthonormal ℂ u) (v : H) :
    ∑ i : Fin m, ‖⟪u i, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  simpa using hu.sum_inner_products_le v

private lemma opNorm_le_schatten2Norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    ENNReal.ofReal ‖T‖ ≤ schatten2Norm T := by
  by_cases htop : schatten2Norm T = ⊤
  · rw [htop]; exact le_top
  · have hbound : ‖T‖ ≤ (schatten2Norm T).toReal := by
      refine ContinuousLinearMap.opNorm_le_bound T ENNReal.toReal_nonneg fun v => ?_
      by_cases hv : v = 0
      · simp [hv]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : H := (‖v‖⁻¹ : ℝ) • v
        have hu_norm : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        let e : Fin 1 → H := fun _ => u
        have he : Orthonormal ℂ e := by
          refine orthonormal_iff_ite.mpr fun i j => ?_
          have hij : i = j := Subsingleton.elim i j
          subst hij
          simp [e, inner_self_eq_norm_sq_to_K, hu_norm]
        have hsq : ENNReal.ofReal (‖T u‖ ^ 2) ≤
            ⨆ (n : ℕ) (e' : Fin n → H) (_ : Orthonormal ℂ e'),
              ∑ i : Fin n, ENNReal.ofReal (‖T (e' i)‖ ^ 2) := by
          calc
            ENNReal.ofReal (‖T u‖ ^ 2)
                = ∑ i : Fin 1, ENNReal.ofReal (‖T (e i)‖ ^ 2) := by simp [e]
            _ ≤ ⨆ (_ : Orthonormal ℂ e), ∑ i : Fin 1, ENNReal.ofReal (‖T (e i)‖ ^ 2) :=
                le_iSup (fun _ : Orthonormal ℂ e => ∑ i : Fin 1, ENNReal.ofReal (‖T (e i)‖ ^ 2)) he
            _ ≤ ⨆ (e' : Fin 1 → H) (_ : Orthonormal ℂ e'),
                  ∑ i : Fin 1, ENNReal.ofReal (‖T (e' i)‖ ^ 2) :=
                le_iSup (fun e' : Fin 1 → H =>
                  ⨆ (_ : Orthonormal ℂ e'), ∑ i : Fin 1, ENNReal.ofReal (‖T (e' i)‖ ^ 2)) e
            _ ≤ _ :=
                le_iSup (fun n : ℕ =>
                  ⨆ (e' : Fin n → H) (_ : Orthonormal ℂ e'),
                    ∑ i : Fin n, ENNReal.ofReal (‖T (e' i)‖ ^ 2)) 1
        have hle : ENNReal.ofReal ‖T u‖ ≤ schatten2Norm T := by
          have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2)
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2)]
            at hr
          have hpow : (‖T u‖ ^ 2) ^ ((1 : ℝ) / 2) = ‖T u‖ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
            norm_num
          rw [hpow] at hr
          exact hr
        have hTu : ‖T u‖ ≤ (schatten2Norm T).toReal := by
          have := ENNReal.toReal_mono htop hle
          rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
        have hTu_eq : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
          simp [u, T.map_smul_of_tower, norm_smul]
        rw [hTu_eq] at hTu
        calc
          ‖T v‖ = (‖v‖⁻¹ * ‖T v‖) * ‖v‖ := by field_simp [hv_pos.ne']
          _ ≤ (schatten2Norm T).toReal * ‖v‖ :=
              mul_le_mul_of_nonneg_right hTu (norm_nonneg v)
    calc
      ENNReal.ofReal ‖T‖ ≤ ENNReal.ofReal (schatten2Norm T).toReal :=
        ENNReal.ofReal_le_ofReal hbound
      _ = schatten2Norm T := ENNReal.ofReal_toReal htop

private lemma tendsto_opNorm_zero_of_schatten2Norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H →L[ℂ] H} {x₀ : H →L[ℂ] H}
    (hx : Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖x n - x₀‖) atTop (𝓝 0) := by
  have hof : Tendsto (fun n : ℕ => ENNReal.ofReal ‖x n - x₀‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun _ => bot_le) (fun n => opNorm_le_schatten2Norm (x n - x₀))
  have htr : Tendsto (fun n : ℕ => (ENNReal.ofReal ‖x n - x₀‖).toReal) atTop (𝓝 (0 : ENNReal).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hof
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using htr

private lemma det_fatou {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H →L[ℂ] H} {x₀ : H →L[ℂ] H}
    (hx : Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0)) :
    schatten1Norm x₀ ≤ liminf (fun n : ℕ => schatten1Norm (x n)) atTop := by
  have hop := tendsto_opNorm_zero_of_schatten2Norm hx
  unfold schatten1Norm
  refine iSup_le fun m => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => ?_
  have hterm : ∀ i : Fin m,
      Tendsto (fun n : ℕ => ENNReal.ofReal ‖⟪e i, x n (f i)⟫_ℂ‖) atTop
        (𝓝 (ENNReal.ofReal ‖⟪e i, x₀ (f i)⟫_ℂ‖)) := by
    intro i
    have hinner : Tendsto (fun n : ℕ => ⟪e i, x n (f i)⟫_ℂ) atTop (𝓝 ⟪e i, x₀ (f i)⟫_ℂ) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hop
        (fun _ => norm_nonneg _) (fun n => ?_)
      have hsub : ⟪e i, x n (f i)⟫_ℂ - ⟪e i, x₀ (f i)⟫_ℂ = ⟪e i, (x n - x₀) (f i)⟫_ℂ := by
        rw [← inner_sub_right]; rfl
      rw [hsub]
      calc
        ‖⟪e i, (x n - x₀) (f i)⟫_ℂ‖ ≤ ‖e i‖ * ‖(x n - x₀) (f i)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖x n - x₀‖ * ‖f i‖) := by
            rw [he.1 i, one_mul, one_mul]
            exact ContinuousLinearMap.le_opNorm (x n - x₀) (f i)
        _ = ‖x n - x₀‖ := by rw [hf.1 i, mul_one, one_mul]
    exact (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp hinner
  have hsum : Tendsto (fun n : ℕ => ∑ i : Fin m, ENNReal.ofReal ‖⟪e i, x n (f i)⟫_ℂ‖) atTop
      (𝓝 (∑ i : Fin m, ENNReal.ofReal ‖⟪e i, x₀ (f i)⟫_ℂ‖)) :=
    tendsto_finsetSum Finset.univ fun i _ => hterm i
  rw [← hsum.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
  show ∑ i : Fin m, ENNReal.ofReal ‖⟪e i, x n (f i)⟫_ℂ‖ ≤
    ⨆ (k : ℕ) (e' : Fin k → H) (f' : Fin k → H) (_ : Orthonormal ℂ e') (_ : Orthonormal ℂ f'),
      ∑ i : Fin k, ENNReal.ofReal ‖⟪e' i, x n (f' i)⟫_ℂ‖
  exact le_iSup_of_le m (le_iSup_of_le e (le_iSup_of_le f (le_iSup_of_le he (le_iSup_of_le hf le_rfl))))

private noncomputable def rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H) : H →L[ℂ] H :=
  (innerSL ℂ u).smulRight u

private noncomputable def diagOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) (s : Finset ℕ) (c : ℕ → ℝ) : H →L[ℂ] H :=
  ∑ k ∈ s, (c k : ℂ) • rankOne (e k)

private lemma diagOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) (s : Finset ℕ) (c : ℕ → ℝ) (v : H) :
    diagOp e s c v = ∑ k ∈ s, (c k : ℂ) • (⟪e k, v⟫_ℂ • e k) := by
  simp [diagOp, rankOne]

private lemma diagOp_apply_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℝ) (j : ℕ) :
    diagOp e s c (e j) = if j ∈ s then (c j : ℂ) • e j else 0 := by
  rw [diagOp_apply]
  have hterm : ∀ k : ℕ, (c k : ℂ) • (⟪e k, e j⟫_ℂ • e k) =
      if k = j then (c j : ℂ) • e j else 0 := by
    intro k
    rw [orthonormal_iff_ite.mp he k j]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hterm]
  simp

private lemma schatten1Norm_diagOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ k ∈ s, 0 ≤ c k) :
    schatten1Norm (diagOp e s c) = ∑ k ∈ s, ENNReal.ofReal (c k) := by
  apply le_antisymm
  · unfold schatten1Norm
    refine iSup_le fun m => iSup_le fun u => iSup_le fun v => iSup_le fun hu => iSup_le fun hv => ?_
    have hreal : ∑ i : Fin m, ‖⟪u i, diagOp e s c (v i)⟫_ℂ‖ ≤ ∑ k ∈ s, c k := by
      have hterm : ∀ i : Fin m,
          ‖⟪u i, diagOp e s c (v i)⟫_ℂ‖ ≤
            ∑ k ∈ s, c k * (‖⟪e k, v i⟫_ℂ‖ * ‖⟪u i, e k⟫_ℂ‖) := by
        intro i
        rw [diagOp_apply, inner_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [inner_smul_right, inner_smul_right, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hc k hk)]
      calc
        ∑ i : Fin m, ‖⟪u i, diagOp e s c (v i)⟫_ℂ‖
            ≤ ∑ i : Fin m, ∑ k ∈ s, c k * (‖⟪e k, v i⟫_ℂ‖ * ‖⟪u i, e k⟫_ℂ‖) :=
              Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ k ∈ s, c k * ∑ i : Fin m, ‖⟪e k, v i⟫_ℂ‖ * ‖⟪u i, e k⟫_ℂ‖ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
        _ ≤ ∑ k ∈ s, c k * 1 := by
              refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hc k hk)
              have ham : ∑ i : Fin m, ‖⟪e k, v i⟫_ℂ‖ * ‖⟪u i, e k⟫_ℂ‖ ≤
                  ∑ i : Fin m, (‖⟪v i, e k⟫_ℂ‖ ^ 2 + ‖⟪u i, e k⟫_ℂ‖ ^ 2) / 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hsym : ‖⟪e k, v i⟫_ℂ‖ = ‖⟪v i, e k⟫_ℂ‖ := by
                  rw [← inner_conj_symm, RCLike.norm_conj]
                rw [hsym]
                nlinarith [sq_nonneg (‖⟪v i, e k⟫_ℂ‖ - ‖⟪u i, e k⟫_ℂ‖)]
              have hv_bes : ∑ i : Fin m, ‖⟪v i, e k⟫_ℂ‖ ^ 2 ≤ 1 := by
                calc
                  ∑ i : Fin m, ‖⟪v i, e k⟫_ℂ‖ ^ 2 ≤ ‖e k‖ ^ 2 := bessel_fin hv (e k)
                  _ = 1 := by rw [he.1 k, one_pow]
              have hu_bes : ∑ i : Fin m, ‖⟪u i, e k⟫_ℂ‖ ^ 2 ≤ 1 := by
                calc
                  ∑ i : Fin m, ‖⟪u i, e k⟫_ℂ‖ ^ 2 ≤ ‖e k‖ ^ 2 := bessel_fin hu (e k)
                  _ = 1 := by rw [he.1 k, one_pow]
              calc
                ∑ i : Fin m, ‖⟪e k, v i⟫_ℂ‖ * ‖⟪u i, e k⟫_ℂ‖
                    ≤ (∑ i : Fin m, ‖⟪v i, e k⟫_ℂ‖ ^ 2 + ∑ i : Fin m, ‖⟪u i, e k⟫_ℂ‖ ^ 2) / 2 := by
                      rw [← Finset.sum_add_distrib, Finset.sum_div]
                      exact ham
                _ ≤ (1 + 1) / 2 := by linarith
                _ = 1 := by norm_num
        _ = ∑ k ∈ s, c k := by simp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg hc]
    exact ENNReal.ofReal_le_ofReal hreal
  · let ι : Fin s.card ≃ s := s.equivFin.symm
    let u : Fin s.card → H := fun i => e (ι i).1
    have hu : Orthonormal ℂ u := he.comp (fun i => (ι i).1) fun i j hij =>
      ι.injective (Subtype.ext hij)
    calc
      ∑ k ∈ s, ENNReal.ofReal (c k)
          = ∑ k : s, ENNReal.ofReal (c k.1) := (Finset.sum_attach s (fun k => ENNReal.ofReal (c k))).symm
      _ = ∑ i : Fin s.card, ENNReal.ofReal (c (ι i).1) :=
          (Equiv.sum_comp ι (fun k : s => ENNReal.ofReal (c k.1))).symm
      _ = ∑ i : Fin s.card, ENNReal.ofReal ‖⟪u i, diagOp e s c (u i)⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmem : (ι i).1 ∈ s := (ι i).2
          simp [u, diagOp_apply_basis he s c (ι i).1,
            inner_self_eq_norm_sq_to_K, he.1 (ι i).1, abs_of_nonneg (hc _ hmem)]
      _ ≤ schatten1Norm (diagOp e s c) := by
          unfold schatten1Norm
          exact le_iSup_of_le s.card (le_iSup_of_le u (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu le_rfl))))

private lemma norm_diagOp_apply_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℝ) (v : H) :
    ‖diagOp e s c v‖ ^ 2 = ∑ k ∈ s, (c k) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
  rw [diagOp_apply]
  have h1 : (‖∑ k ∈ s, (c k : ℂ) • (⟪e k, v⟫_ℂ • e k)‖ ^ 2 : ℝ) =
      RCLike.re ⟪∑ k ∈ s, (c k : ℂ) • (⟪e k, v⟫_ℂ • e k),
        ∑ j ∈ s, (c j : ℂ) • (⟪e j, v⟫_ℂ • e j)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp he]
  have hsimp : ∀ k ∈ s,
      ∑ j ∈ s, starRingEnd ℂ ((c k : ℂ) * ⟪e k, v⟫_ℂ) *
          ((c j : ℂ) * ⟪e j, v⟫_ℂ * (if k = j then (1 : ℂ) else 0)) =
        (((c k) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro k hk
    have hite : ∀ j : ℕ,
        starRingEnd ℂ ((c k : ℂ) * ⟪e k, v⟫_ℂ) *
            ((c j : ℂ) * ⟪e j, v⟫_ℂ * (if k = j then (1 : ℂ) else 0)) =
          if j = k then starRingEnd ℂ ((c k : ℂ) * ⟪e k, v⟫_ℂ) * ((c k : ℂ) * ⟪e k, v⟫_ℂ)
          else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hjk, hkj]
    simp_rw [hite]
    rw [Finset.sum_ite_eq' s k, if_pos hk]
    have hconj : starRingEnd ℂ ((c k : ℂ) * ⟪e k, v⟫_ℂ) * ((c k : ℂ) * ⟪e k, v⟫_ℂ) =
        ((‖(c k : ℂ) * ⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast; rfl
    simpa [norm_mul, mul_pow, Complex.norm_real] using hconj
  have hsum : ∑ k ∈ s, ∑ j ∈ s,
      (starRingEnd ℂ (c k : ℂ)) * ((starRingEnd ℂ ⟪e k, v⟫_ℂ) *
        ((c j : ℂ) * (⟪e j, v⟫_ℂ * if k = j then (1 : ℂ) else 0))) =
      ∑ k ∈ s, (((c k) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← hsimp k hk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  rw [hsum, map_sum]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

private lemma schatten2Norm_sq_diagOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℝ)
    {m : ℕ} {u : Fin m → H} (hu : Orthonormal ℂ u) :
    ∑ i : Fin m, ENNReal.ofReal (‖diagOp e s c (u i)‖ ^ 2) ≤
      ∑ k ∈ s, ENNReal.ofReal ((c k) ^ 2) := by
  have hreal : ∑ i : Fin m, ‖diagOp e s c (u i)‖ ^ 2 ≤ ∑ k ∈ s, (c k) ^ 2 := by
    simp_rw [norm_diagOp_apply_sq he s c]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    have hbes : ∑ i : Fin m, ‖⟪e k, u i⟫_ℂ‖ ^ 2 ≤ 1 := by
      have hsym : ∀ i : Fin m, ‖⟪e k, u i⟫_ℂ‖ ^ 2 = ‖⟪u i, e k⟫_ℂ‖ ^ 2 := fun i => by
        rw [← inner_conj_symm, RCLike.norm_conj]
      simp_rw [hsym]
      calc
        ∑ i : Fin m, ‖⟪u i, e k⟫_ℂ‖ ^ 2 ≤ ‖e k‖ ^ 2 := bessel_fin hu (e k)
        _ = 1 := by rw [he.1 k, one_pow]
    calc
      (c k) ^ 2 * ∑ i : Fin m, ‖⟪e k, u i⟫_ℂ‖ ^ 2 ≤ (c k) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hbes (sq_nonneg _)
      _ = (c k) ^ 2 := mul_one _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma schatten2Norm_diagOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) (s : Finset ℕ) (c : ℕ → ℝ) :
    schatten2Norm (diagOp e s c) ≤ (∑ k ∈ s, ENNReal.ofReal ((c k) ^ 2)) ^ ((1 : ℝ) / 2) := by
  unfold schatten2Norm
  refine ENNReal.rpow_le_rpow ?_ (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2)
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun hu => schatten2Norm_sq_diagOp_le he s c hu

private lemma schatten1Norm_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    schatten1Norm (0 : H →L[ℂ] H) = 0 := by
  unfold schatten1Norm
  simp

private lemma schatten2Norm_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    schatten2Norm (0 : H →L[ℂ] H) = 0 := by
  unfold schatten2Norm
  simp

private lemma unit_norm_drop_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
      (∀ n : ℕ, schatten1Norm (x n) = 1) ∧
      schatten2Norm x₀ < ⊤ ∧
      Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
      schatten1Norm x₀ = 0 := by
  let x : ℕ → H →L[ℂ] H := fun n => diagOp e (Finset.range (n + 1)) (fun _ => 1 / ((n + 1 : ℕ) : ℝ))
  refine ⟨x, 0, ?_, ?_, ?_, schatten1Norm_zero⟩
  · intro n
    rw [schatten1Norm_diagOp_eq he _ _ (fun _ _ => by positivity)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hpos, ENNReal.ofReal_one]
  · rw [schatten2Norm_zero]; exact ENNReal.zero_lt_top
  · have hbound : ∀ n : ℕ, schatten2Norm (x n - 0) ≤
        (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2) := by
      intro n
      rw [sub_zero]
      refine (schatten2Norm_diagOp_le he _ _).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp [hpos]
      rw [heq]
    have ht0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht1 : Tendsto (fun n : ℕ => (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).comp
        ENNReal.continuous_ofReal).continuousAt.tendsto.comp ht0
      simpa [Function.comp_def] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
      (fun _ => bot_le) hbound

private lemma inv_sq_tail_le (n : ℕ) (hn : 1 ≤ n) :
    ∑' k : ℕ, ENNReal.ofReal ((1 / ((n + k + 1 : ℕ) : ℝ)) ^ 2) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htele : ∑ k ∈ Finset.range M, (1 / ((n + k + 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ k ∈ Finset.range M, (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hpos1 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((n + k + 1 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ) =
        1 / (((n + k : ℕ) : ℝ) * ((n + k + 1 : ℕ) : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']
      push_cast; ring
    rw [hdiff, one_div_pow]
    exact one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (by
      have hle : ((n + k : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (n + k)
      nlinarith)
  have hsum_tele : ∑ k ∈ Finset.range M, (1 / ((n + k : ℕ) : ℝ) - 1 / ((n + k + 1 : ℕ) : ℝ)) =
      1 / (n : ℝ) - 1 / ((n + M : ℕ) : ℝ) := by
    clear htele
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have : n + (M + 1) = n + M + 1 := by omega
      rw [this]
      ring
  calc
    ∑ k ∈ Finset.range M, (1 / ((n + k + 1 : ℕ) : ℝ)) ^ 2
        ≤ 1 / (n : ℝ) - 1 / ((n + M : ℕ) : ℝ) := htele.trans_eq hsum_tele
    _ ≤ 1 / (n : ℝ) := sub_le_self _ (by positivity)

private lemma inv_sq_tsum_lt_top :
    (∑' k : ℕ, ENNReal.ofReal ((1 / ((k + 1 : ℕ) : ℝ)) ^ 2)) < ⊤ := by
  have hle : (∑' k : ℕ, ENNReal.ofReal ((1 / ((k + 1 : ℕ) : ℝ)) ^ 2)) ≤ ENNReal.ofReal 2 := by
    refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    cases M with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range M, ENNReal.ofReal ((1 / ((k + 1 + 1 : ℕ) : ℝ)) ^ 2) ≤
          ENNReal.ofReal 1 := by
        have h1 := inv_sq_tail_le 1 le_rfl
        have h2 : ∑ k ∈ Finset.range M, ENNReal.ofReal ((1 / ((k + 1 + 1 : ℕ) : ℝ)) ^ 2) =
            ∑ k ∈ Finset.range M, ENNReal.ofReal ((1 / ((1 + k + 1 : ℕ) : ℝ)) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => by ring_nf
        rw [h2]
        refine (ENNReal.sum_le_tsum (Finset.range M)).trans ?_
        simpa using h1
      calc
        ∑ k ∈ Finset.range M, ENNReal.ofReal ((1 / ((k + 1 + 1 : ℕ) : ℝ)) ^ 2) +
            ENNReal.ofReal ((1 / ((0 + 1 : ℕ) : ℝ)) ^ 2)
            ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := by
              have h0 : ENNReal.ofReal ((1 / ((0 + 1 : ℕ) : ℝ)) ^ 2) = ENNReal.ofReal 1 := by
                norm_num
              rw [h0]
              gcongr
        _ = ENNReal.ofReal 2 := by
              rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma non_trace_class_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ (y : ℕ → H →L[ℂ] H) (y₀ : H →L[ℂ] H),
      (∀ n : ℕ, schatten1Norm (y n) < ⊤) ∧
      schatten2Norm y₀ < ⊤ ∧
      Tendsto (fun n : ℕ => schatten2Norm (y n - y₀)) atTop (𝓝 0) ∧
      schatten1Norm y₀ = ⊤ := by
  let a : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k => by positivity
  let y : ℕ → H →L[ℂ] H := fun n => diagOp e (Finset.range n) a
  have hy_sub : ∀ m n : ℕ, m ≤ n → y n - y m = diagOp e (Finset.Ico m n) a := by
    intro m n hmn
    change ∑ k ∈ Finset.range n, (a k : ℂ) • rankOne (e k) -
      ∑ k ∈ Finset.range m, (a k : ℂ) • rankOne (e k) =
      ∑ k ∈ Finset.Ico m n, (a k : ℂ) • rankOne (e k)
    have hsplit := Finset.sum_range_add_sum_Ico (fun k => (a k : ℂ) • rankOne (e k)) hmn
    exact sub_eq_of_eq_add' hsplit.symm
  have hy_op_le : ∀ m n : ℕ, m ≤ n → ‖y n - y m‖ ≤ a m := by
    intro m n hmn
    rw [hy_sub m n hmn]
    refine ContinuousLinearMap.opNorm_le_bound _ (ha_nonneg m) fun v => ?_
    have hsq : ‖diagOp e (Finset.Ico m n) a v‖ ^ 2 ≤ (a m * ‖v‖) ^ 2 := by
      rw [norm_diagOp_apply_sq he (Finset.Ico m n) a v, mul_pow]
      have hterm : ∑ k ∈ Finset.Ico m n, (a k) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤
          ∑ k ∈ Finset.Ico m n, (a m) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
        have hle : a k ≤ a m := by
          dsimp [a]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)
        exact pow_le_pow_left₀ (ha_nonneg k) hle 2
      have hbes : ∑ k ∈ Finset.Ico m n, ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        let s := Finset.Ico m n
        let ι : Fin s.card ≃ s := s.equivFin.symm
        let u : Fin s.card → H := fun i => e (ι i).1
        have hu : Orthonormal ℂ u := he.comp (fun i => (ι i).1) fun i j hij =>
          ι.injective (Subtype.ext hij)
        calc
          ∑ k ∈ s, ‖⟪e k, v⟫_ℂ‖ ^ 2
              = ∑ k : s, ‖⟪e k.1, v⟫_ℂ‖ ^ 2 := (Finset.sum_attach s _).symm
          _ = ∑ i : Fin s.card, ‖⟪u i, v⟫_ℂ‖ ^ 2 := (Equiv.sum_comp ι _).symm
          _ ≤ ‖v‖ ^ 2 := bessel_fin hu v
      calc
        ∑ k ∈ Finset.Ico m n, (a k) ^ 2 * ‖⟪e k, v⟫_ℂ‖ ^ 2
            ≤ (a m) ^ 2 * ∑ k ∈ Finset.Ico m n, ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
              rw [Finset.mul_sum]; exact hterm
        _ ≤ (a m) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hbes (sq_nonneg _)
    nlinarith [norm_nonneg (diagOp e (Finset.Ico m n) a v), mul_nonneg (ha_nonneg m) (norm_nonneg v)]
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      calc
        ‖y n - y m‖ ≤ a m := hy_op_le m n hmn
        _ ≤ a N := by
            dsimp [a]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        _ < ε := by simpa [a] using hN
    · calc
        ‖y m - y n‖ ≤ a n := hy_op_le n m hnm
        _ ≤ a N := by
            dsimp [a]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        _ < ε := by simpa [a] using hN
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hy₀_basis : ∀ k : ℕ, y₀ (e k) = (a k : ℂ) • e k := by
    intro k
    have heval : Tendsto (fun n : ℕ => y n (e k)) atTop (𝓝 (y₀ (e k))) :=
      (ContinuousLinearMap.apply ℂ H (e k)).continuous.continuousAt.tendsto.comp hy₀
    have hev : ∀ᶠ n : ℕ in atTop, y n (e k) = (a k : ℂ) • e k := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn => ?_⟩
      simp [y, diagOp_apply_basis he _ a k, Finset.mem_range.mpr hn]
    exact tendsto_nhds_unique heval (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have htail_bound : ∀ n : ℕ, ∀ m : ℕ, ∀ u : Fin m → H, Orthonormal ℂ u →
      ∑ i : Fin m, ENNReal.ofReal (‖(y n - y₀) (u i)‖ ^ 2) ≤
        ∑' k : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2) := by
    intro n m u hu
    have hlim : Tendsto (fun N : ℕ => ∑ i : Fin m, ENNReal.ofReal (‖(y n - y N) (u i)‖ ^ 2))
        atTop (𝓝 (∑ i : Fin m, ENNReal.ofReal (‖(y n - y₀) (u i)‖ ^ 2))) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      have h1 : Tendsto (fun N : ℕ => (y n - y N) (u i)) atTop (𝓝 ((y n - y₀) (u i))) := by
        have hsub : Tendsto (fun N : ℕ => y n - y N) atTop (𝓝 (y n - y₀)) :=
          tendsto_const_nhds.sub hy₀
        exact (ContinuousLinearMap.apply ℂ H (u i)).continuous.continuousAt.tendsto.comp hsub
      exact (ENNReal.continuous_ofReal.comp ((continuous_pow 2).comp continuous_norm)).continuousAt.tendsto.comp h1
    refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨n, fun N hN => ?_⟩)
    have hrev : ∀ i : Fin m, ‖(y n - y N) (u i)‖ ^ 2 = ‖(y N - y n) (u i)‖ ^ 2 := by
      intro i
      have : (y n - y N) (u i) = -((y N - y n) (u i)) := by simp [sub_eq_add_neg]
      rw [this, norm_neg]
    simp_rw [hrev, hy_sub n N hN]
    have hstep1 : ∑ i : Fin m, ENNReal.ofReal (‖diagOp e (Finset.Ico n N) a (u i)‖ ^ 2) ≤
        ∑ k ∈ Finset.Ico n N, ENNReal.ofReal ((a k) ^ 2) :=
      schatten2Norm_sq_diagOp_le he (Finset.Ico n N) a hu
    refine hstep1.trans ?_
    have hshift : ∑ k ∈ Finset.Ico n N, ENNReal.ofReal ((a k) ^ 2) =
        ∑ k ∈ Finset.range (N - n), ENNReal.ofReal ((a (n + k)) ^ 2) := by
      have h1 : Finset.Ico n N = (Finset.range (N - n)).map (addLeftEmbedding n) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨hk1, hk2⟩; exact ⟨k - n, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [h1, Finset.sum_map]
      rfl
    rw [hshift]
    exact ENNReal.sum_le_tsum (Finset.range (N - n))
  have hs2_tail : ∀ n : ℕ,
      schatten2Norm (y n - y₀) ≤ (∑' k : ℕ, ENNReal.ofReal ((a (n + k)) ^ 2)) ^ ((1 : ℝ) / 2) := by
    intro n
    unfold schatten2Norm
    refine ENNReal.rpow_le_rpow ?_ (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2)
    exact iSup_le fun m => iSup_le fun u => iSup_le fun hu => htail_bound n m u hu
  refine ⟨y, y₀, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [schatten1Norm_diagOp_eq he _ _ (fun k _ => ha_nonneg k)]
    exact ENNReal.sum_lt_top.mpr fun k _ => ENNReal.ofReal_lt_top
  · have h0 := hs2_tail 0
    have hy0_zero : y 0 = 0 := by simp [y, diagOp]
    have hneg : schatten2Norm y₀ = schatten2Norm (y 0 - y₀) := by
      rw [hy0_zero, zero_sub]
      unfold schatten2Norm
      simp
    rw [hneg]
    refine lt_of_le_of_lt h0 ?_
    have hfin : (∑' k : ℕ, ENNReal.ofReal ((a (0 + k)) ^ 2)) < ⊤ := by
      simpa [a] using inv_sq_tsum_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  · have hlim : Tendsto (fun n : ℕ => (ENNReal.ofReal (1 / (n : ℝ))) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).comp
        ENNReal.continuous_ofReal).continuousAt.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
      simpa [Function.comp_def] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    exact (hs2_tail n).trans (ENNReal.rpow_le_rpow (by simpa [a] using inv_sq_tail_le n hn) (by positivity))
  · rw [eq_top_iff]
    have hlower : ∀ N : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range N, a k) ≤ schatten1Norm y₀ := by
      intro N
      let u : Fin N → H := fun i => e i.1
      have hu : Orthonormal ℂ u := he.comp Fin.val Fin.val_injective
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => ha_nonneg k)]
      calc
        ∑ k ∈ Finset.range N, ENNReal.ofReal (a k)
            = ∑ i : Fin N, ENNReal.ofReal (a i.1) := (Fin.sum_univ_eq_sum_range _ N).symm
        _ = ∑ i : Fin N, ENNReal.ofReal ‖⟪u i, y₀ (u i)⟫_ℂ‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [u, hy₀_basis i.1, inner_self_eq_norm_sq_to_K,
              he.1 i.1, abs_of_nonneg (ha_nonneg i.1)]
        _ ≤ schatten1Norm y₀ := by
            unfold schatten1Norm
            exact le_iSup_of_le N (le_iSup_of_le u (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le hu le_rfl))))
    have hharm : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k) atTop atTop := by
      have hns : ¬ Summable a := by
        intro hs
        have h1 : Summable (fun n : ℕ => ((n : ℝ)⁻¹)) := by
          rw [← summable_nat_add_iff 1]
          simpa [a, one_div] using hs
        exact Real.not_summable_natCast_inv h1
      exact not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nonneg |>.mp hns
    have htop_lim : Tendsto (fun N : ℕ => ENNReal.ofReal (∑ k ∈ Finset.range N, a k)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp hharm
    exact le_of_tendsto' htop_lim hlower

private def unitCube (d : ℕ) (hd : 0 < d) (k : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j : Fin d =>
    if j = ⟨0, hd⟩ then Set.Ico (k : ℝ) ((k : ℝ) + 1) else Set.Ico (0 : ℝ) 1

private lemma unitCube_measurableSet (d : ℕ) (hd : 0 < d) (k : ℕ) :
    MeasurableSet (unitCube d hd k) := by
  refine MeasurableSet.univ_pi fun j => ?_
  split_ifs <;> exact measurableSet_Ico

private lemma unitCube_volume (d : ℕ) (hd : 0 < d) (k : ℕ) :
    (volume : Measure (Fin d → ℝ)) (unitCube d hd k) = 1 := by
  unfold unitCube
  have hpi : (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) := rfl
  rw [hpi, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp [Real.volume_Ico]

private lemma unitCube_disjoint (d : ℕ) (hd : 0 < d) {k m : ℕ} (hkm : k ≠ m) :
    Disjoint (unitCube d hd k) (unitCube d hd m) := by
  rw [Set.disjoint_left]
  intro x hxk hxm
  have h1 := hxk ⟨0, hd⟩ (Set.mem_univ _)
  have h2 := hxm ⟨0, hd⟩ (Set.mem_univ _)
  simp only [↓reduceIte, Set.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hle : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hlt
    linarith
  · have hle : ((m : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith

private lemma exists_orthonormal_Lp (d : ℕ) (hd : 0 < d) :
    ∃ e : ℕ → Lp ℂ 2 (volume : Measure (Fin d → ℝ)), Orthonormal ℂ e := by
  let e : ℕ → Lp ℂ 2 (volume : Measure (Fin d → ℝ)) := fun k =>
    indicatorConstLp 2 (unitCube_measurableSet d hd k)
      (by rw [unitCube_volume d hd k]; exact ENNReal.one_ne_top) (1 : ℂ)
  refine ⟨e, orthonormal_iff_ite.mpr fun k m => ?_⟩
  by_cases hkm : k = m
  · subst hkm
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
    have hnorm : ‖e k‖ = 1 := by
      dsimp [e]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real, unitCube_volume d hd k]
      simp
    simp [hnorm]
  · rw [if_neg hkm, L2.inner_def]
    have h1 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Fin d → ℝ)))
      (hs := unitCube_measurableSet d hd k)
      (hμs := by rw [unitCube_volume d hd k]; exact ENNReal.one_ne_top) (c := (1 : ℂ))
    have h2 := indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure (Fin d → ℝ)))
      (hs := unitCube_measurableSet d hd m)
      (hμs := by rw [unitCube_volume d hd m]; exact ENNReal.one_ne_top) (c := (1 : ℂ))
    have hae : (fun x : Fin d → ℝ => ⟪(e k : (Fin d → ℝ) → ℂ) x, (e m : (Fin d → ℝ) → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun _ => (0 : ℂ) := by
      filter_upwards [h1, h2] with x hx1 hx2
      dsimp [e] at hx1 hx2 ⊢
      rw [hx1, hx2]
      by_cases hxk : x ∈ unitCube d hd k
      · have hxm : x ∉ unitCube d hd m :=
          Set.disjoint_left.mp (unitCube_disjoint d hd hkm) hxk
        simp [Set.indicator_of_notMem hxm]
      · simp [Set.indicator_of_notMem hxk]
    rw [integral_congr_ae hae, integral_zero]

private lemma ennreal_tendsto_zero_of_tsum_ne_top {a : ℕ → ENNReal}
    (ha : (∑' k : ℕ, a k) ≠ ⊤) :
    Tendsto a atTop (𝓝 0) := by
  have ha_ne_top : ∀ k : ℕ, a k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ha (ENNReal.le_tsum k)
  have hsum_real : Summable (fun k : ℕ => (a k).toReal) := by
    refine summable_of_sum_le (fun _ => ENNReal.toReal_nonneg) (c := (∑' k : ℕ, a k).toReal) fun s => ?_
    rw [← ENNReal.toReal_sum (fun k _ => ha_ne_top k)]
    exact ENNReal.toReal_mono ha (ENNReal.sum_le_tsum s)
  have ht_real : Tendsto (fun k : ℕ => (a k).toReal) atTop (𝓝 0) :=
    hsum_real.tendsto_atTop_zero
  have ht_of : Tendsto (fun k : ℕ => ENNReal.ofReal (a k).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
  exact ht_of.congr fun k => ENNReal.ofReal_toReal (ha_ne_top k)

private lemma random_fatou {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → H →L[ℂ] H) (X₀ : Ω → H →L[ℂ] H)
    (hm1 : ∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten1Norm (X n ω)) μ)
    (hm2 : ∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten2Norm (X n ω - X₀ ω)) μ)
    (hconv : Tendsto (fun n : ℕ => ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ) atTop (𝓝 0)) :
    ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ ≤
      liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop := by
  set L : ENNReal := liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  · have hpick : ∀ k : ℕ, ∃ m : ℕ,
        (∫⁻ ω : Ω, schatten1Norm (X m ω) ∂μ) ≤ L + ((k + 1 : ℕ) : ENNReal)⁻¹ ∧
        (∫⁻ ω : Ω, schatten2Norm (X m ω - X₀ ω) ∂μ) ≤ (2⁻¹ : ENNReal) ^ k := by
      intro k
      have hpos_pow : (0 : ENNReal) < (2⁻¹ : ENNReal) ^ k :=
        ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
      have hev : ∀ᶠ m : ℕ in atTop,
          (∫⁻ ω : Ω, schatten2Norm (X m ω - X₀ ω) ∂μ) ≤ (2⁻¹ : ENNReal) ^ k := by
        have hlt := hconv.eventually (gt_mem_nhds hpos_pow)
        exact hlt.mono fun _ h => le_of_lt h
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      have hL_eq : L = ⨆ n : ℕ, ⨅ m ≥ n, ∫⁻ ω : Ω, schatten1Norm (X m ω) ∂μ := by
        simpa [L] using Filter.liminf_eq_iSup_iInf_of_nat
          (u := fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ)
      have hinf_le : (⨅ m ≥ N, ∫⁻ ω : Ω, schatten1Norm (X m ω) ∂μ) ≤ L := by
        rw [hL_eq]
        exact le_iSup (fun n : ℕ => ⨅ m ≥ n, ∫⁻ ω : Ω, schatten1Norm (X m ω) ∂μ) N
      have hinv_pos : (0 : ENNReal) < ((k + 1 : ℕ) : ENNReal)⁻¹ := by
        rw [ENNReal.inv_pos]
        exact ENNReal.natCast_ne_top (k + 1)
      have hlt : (⨅ m ≥ N, ∫⁻ ω : Ω, schatten1Norm (X m ω) ∂μ) <
          L + ((k + 1 : ℕ) : ENNReal)⁻¹ :=
        lt_of_le_of_lt hinf_le (ENNReal.lt_add_right hL hinv_pos.ne')
      rw [iInf_lt_iff] at hlt
      obtain ⟨m, hm⟩ := hlt
      rw [iInf_lt_iff] at hm
      obtain ⟨hmN, hm_lt⟩ := hm
      exact ⟨m, le_of_lt hm_lt, hN m hmN⟩
    choose φ hφ1 hφ2 using hpick
    have htsum_int : (∫⁻ ω : Ω, ∑' k : ℕ, schatten2Norm (X (φ k) ω - X₀ ω) ∂μ) ≠ ⊤ := by
      rw [lintegral_tsum (fun k => hm2 (φ k))]
      have hle : (∑' k : ℕ, ∫⁻ ω : Ω, schatten2Norm (X (φ k) ω - X₀ ω) ∂μ) ≤
          ∑' k : ℕ, (2⁻¹ : ENNReal) ^ k := ENNReal.tsum_le_tsum hφ2
      have hgeom : (∑' k : ℕ, (2⁻¹ : ENNReal) ^ k) = 2 := by
        rw [ENNReal.tsum_geometric]
        have hsub : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
          rw [ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (by norm_num))]
          simpa [one_div] using (ENNReal.add_halves 1).symm
        rw [hsub, inv_inv]
      exact ne_top_of_le_ne_top (by rw [hgeom]; exact ENNReal.ofNat_ne_top) hle
    have hae_fin : ∀ᵐ ω : Ω ∂μ, (∑' k : ℕ, schatten2Norm (X (φ k) ω - X₀ ω)) ≠ ⊤ := by
      have hmeas : AEMeasurable (fun ω : Ω => ∑' k : ℕ, schatten2Norm (X (φ k) ω - X₀ ω)) μ :=
        AEMeasurable.tsum fun k => hm2 (φ k)
      exact (ae_lt_top' hmeas htsum_int).mono fun _ h => h.ne
    have hae_fatou : ∀ᵐ ω : Ω ∂μ,
        schatten1Norm (X₀ ω) ≤ liminf (fun k : ℕ => schatten1Norm (X (φ k) ω)) atTop := by
      filter_upwards [hae_fin] with ω hω
      exact det_fatou (ennreal_tendsto_zero_of_tsum_ne_top hω)
    have hlim_rhs : Tendsto (fun k : ℕ => L + ((k + 1 : ℕ) : ENNReal)⁻¹) atTop (𝓝 L) := by
      have h0 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ENNReal)⁻¹) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ENNReal)) atTop (𝓝 ⊤) :=
          ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
        rw [← ENNReal.inv_top]
        exact tendsto_inv_iff.mpr hnat
      simpa using tendsto_const_nhds.add h0
    calc
      ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ
          ≤ ∫⁻ ω : Ω, liminf (fun k : ℕ => schatten1Norm (X (φ k) ω)) atTop ∂μ :=
            lintegral_mono_ae hae_fatou
      _ ≤ liminf (fun k : ℕ => ∫⁻ ω : Ω, schatten1Norm (X (φ k) ω) ∂μ) atTop :=
            lintegral_liminf_le' fun k => hm1 (φ k)
      _ ≤ liminf (fun k : ℕ => L + ((k + 1 : ℕ) : ENNReal)⁻¹) atTop :=
            Filter.liminf_le_liminf (Eventually.of_forall hφ1)
      _ = L := hlim_rhs.liminf_eq

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_487138.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ _ x x₀ hx
    exact det_fatou hx
  · intro d hd
    obtain ⟨e, he⟩ := exists_orthonormal_Lp d hd
    exact non_trace_class_of_orthonormal he
  · intro d hd
    obtain ⟨e, he⟩ := exists_orthonormal_Lp d hd
    exact unit_norm_drop_of_orthonormal he
  · intro H _ _ _ Ω _ μ X X₀ hm1 hm2 hconv
    exact random_fatou μ X X₀ hm1 hm2 hconv
