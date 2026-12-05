import OMAStatements.S_mo_418343

open MeasureTheory OMA.S_mo_418343

section MO418343

private abbrev denom (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2 + ε ^ 2

private noncomputable def uEps (ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.log (denom ε x / (4 + ε ^ 2))

private lemma denom_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) : 0 < denom ε x := by
  positivity

private lemma contDiff_uEps {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ⊤ (uEps ε) := by
  unfold uEps
  refine ContDiff.log ?_ (fun x => ne_of_gt (div_pos (denom_pos hε x) (by positivity)))
  refine ContDiff.div_const ?_ _
  exact ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).add contDiff_const

private lemma uEps_boundary {ε : ℝ} (hε : 0 < ε) {x : ℝ × ℝ}
    (hx : x.1 ^ 2 + x.2 ^ 2 = 4) : uEps ε x = 0 := by
  unfold uEps denom
  rw [hx, div_self (by positivity), Real.log_one]

private lemma hasFDerivAt_denom (ε : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (denom ε)
      ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1 ^ 2)
      ((2 * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
    simpa [pow_one] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).pow 2
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2 ^ 2)
      ((2 * x.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    simpa [pow_one] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).pow 2
  have h3 := (h1.fun_add h2).fun_add (hasFDerivAt_const (ε ^ 2) x)
  simpa only [add_zero] using h3

private lemma fderiv_uEps_eq {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (uEps ε) = fun x =>
      (2 * x.1 * (denom ε x)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * x.2 * (denom ε x)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  funext x
  have h4 : (4 + ε ^ 2 : ℝ) ≠ 0 := by positivity
  have hd : denom ε x ≠ 0 := ne_of_gt (denom_pos hε x)
  have hdiv := (hasFDerivAt_denom ε x).mul_const (4 + ε ^ 2)⁻¹
  have hlog := hdiv.log (ne_of_gt (mul_pos (denom_pos hε x) (by positivity)))
  have heq : uEps ε = fun y => Real.log (denom ε y * (4 + ε ^ 2)⁻¹) := by
    funext y
    simp only [uEps, div_eq_mul_inv]
  rw [heq, hlog.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  simp [denom]
  field_simp

private lemma second_deriv_uEps {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (uEps ε)) x (1, 0) (1, 0) =
      2 * (x.2 ^ 2 - x.1 ^ 2 + ε ^ 2) / (denom ε x) ^ 2 ∧
    fderiv ℝ (fderiv ℝ (uEps ε)) x (0, 1) (0, 1) =
      2 * (x.1 ^ 2 - x.2 ^ 2 + ε ^ 2) / (denom ε x) ^ 2 := by
  have hd : denom ε x ≠ 0 := ne_of_gt (denom_pos hε x)
  have hinv := (hasDerivAt_inv hd).comp_hasFDerivAt x (hasFDerivAt_denom ε x)
  have hf1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul 2).fun_mul hinv
  have hf2 := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x)).const_mul 2).fun_mul hinv
  have hD2 := (hf1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
    (hf2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hD2f := hD2.fderiv
  dsimp only [Function.comp_apply] at hD2f
  rw [fderiv_uEps_eq hε, hD2f]
  constructor <;>
  · simp [denom]
    field_simp
    ring

private lemma laplacian_uEps {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    laplacian (uEps ε) x = 4 * ε ^ 2 / (denom ε x) ^ 2 := by
  unfold laplacian
  rcases second_deriv_uEps hε x with ⟨h1, h2⟩
  rw [h1, h2]
  have hd : denom ε x ≠ 0 := ne_of_gt (denom_pos hε x)
  field_simp
  ring

private lemma abs_d11_le_opNorm (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    |fderiv ℝ (fderiv ℝ u) x (1, 0) (1, 0)| ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h1 : ‖fderiv ℝ (fderiv ℝ u) x (1, 0) (1, 0)‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x (1, 0)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖fderiv ℝ (fderiv ℝ u) x (1, 0)‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [h10, mul_one] at h1 h2
  exact h1.trans h2

private lemma disk_measurable : MeasurableSet disk :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

private lemma disk_subset_box : disk ⊆ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := by
  intro x hx
  have h : x.1 ^ 2 + x.2 ^ 2 < 4 := hx
  have h1 : x.1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg x.2]
  have h2 : x.2 ^ 2 ≤ 4 := by nlinarith [sq_nonneg x.1]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private lemma volume_disk_le : volume disk ≤ ENNReal.ofReal 16 := by
  have hbox : volume (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) = ENNReal.ofReal 16 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (measure_mono disk_subset_box).trans (le_of_eq hbox)

private lemma Q_subset_disk :
    Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 : ℝ) (3 / 2) ⊆ disk := by
  intro x hx
  rcases hx with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  show x.1 ^ 2 + x.2 ^ 2 < 4
  nlinarith

private lemma volume_Q_eq :
    volume (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 : ℝ) (3 / 2)) = ENNReal.ofReal (1 / 4) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma rhs_norm_le {p ε : ℝ} {M : ℕ} (hp : 1 ≤ p) (hMp : 2 * p ≤ (M : ℝ))
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    (∫ x in disk, |laplacian (uEps ε) x| ^ p * |(x.1 ^ 2 + x.2 ^ 2) ^ M|) ^ (1 / p) ≤
      (16 * (5 : ℝ) ^ M * (4 : ℝ) ^ p) * ε ^ 2 := by
  let g : ℝ × ℝ → ℝ := fun x => (x.1 ^ 2 + x.2 ^ 2) ^ M
  let K : ℝ := 16 * (5 : ℝ) ^ M * (4 : ℝ) ^ p
  have hKpos : 0 < K := by positivity
  have hKge1 : 1 ≤ K := by
    have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ p := Real.one_le_rpow (by norm_num) (by linarith)
    nlinarith
  have hg_cont : Continuous g :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow M
  have hlap_cont : Continuous (laplacian (uEps ε)) := by
    have h : laplacian (uEps ε) = fun x => 4 * ε ^ 2 / (denom ε x) ^ 2 :=
      funext (laplacian_uEps hε_pos)
    rw [h]
    exact continuous_const.div
      ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).add continuous_const).pow 2)
      (fun x => pow_ne_zero 2 (ne_of_gt (denom_pos hε_pos x)))
  have hRHS_cont : Continuous (fun x => |laplacian (uEps ε) x| ^ p * |g x|) :=
    (hlap_cont.abs.rpow_const (fun _ => Or.inr (show 0 ≤ p by linarith))).mul hg_cont.abs
  have hRHS_int : IntegrableOn (fun x => |laplacian (uEps ε) x| ^ p * |g x|) disk :=
    (hRHS_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      disk_subset_box
  have hdisk_fin : volume disk < ⊤ := lt_of_le_of_lt volume_disk_le ENNReal.ofReal_lt_top
  have hRHS_pt : ∀ x ∈ disk,
      |laplacian (uEps ε) x| ^ p * |g x| ≤ (4 : ℝ) ^ p * (5 : ℝ) ^ M * ε ^ (2 * p) := by
    intro x hx
    rw [laplacian_uEps hε_pos x]
    have hd_pos : 0 < denom ε x := denom_pos hε_pos x
    have hr2_nonneg : 0 ≤ x.1 ^ 2 + x.2 ^ 2 := by positivity
    have hg_nonneg : 0 ≤ g x := pow_nonneg hr2_nonneg M
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hg_nonneg]
    have hnum : (4 * ε ^ 2 / denom ε x ^ 2) ^ p =
        (4 : ℝ) ^ p * ε ^ (2 * p) / denom ε x ^ (2 * p) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le,
        ← Real.rpow_natCast (denom ε x) 2, ← Real.rpow_mul hd_pos.le]
      norm_num
    rw [hnum]
    have hd_le5 : denom ε x ≤ 5 := by
      have : x.1 ^ 2 + x.2 ^ 2 < 4 := hx
      nlinarith
    have hg_le : g x ≤ denom ε x ^ (2 * p) * (5 : ℝ) ^ M := by
      have h1 : g x ≤ denom ε x ^ M :=
        pow_le_pow_left₀ hr2_nonneg (by nlinarith) M
      have h2 : denom ε x ^ M = denom ε x ^ (2 * p) * denom ε x ^ ((M : ℝ) - 2 * p) := by
        rw [← Real.rpow_natCast (denom ε x) M, ← Real.rpow_add hd_pos]
        congr 1
        ring
      have h3 : denom ε x ^ ((M : ℝ) - 2 * p) ≤ (5 : ℝ) ^ ((M : ℝ) - 2 * p) :=
        Real.rpow_le_rpow hd_pos.le hd_le5 (by linarith)
      have h4 : (5 : ℝ) ^ ((M : ℝ) - 2 * p) ≤ (5 : ℝ) ^ (M : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_natCast] at h4
      calc
        g x ≤ denom ε x ^ M := h1
        _ = denom ε x ^ (2 * p) * denom ε x ^ ((M : ℝ) - 2 * p) := h2
        _ ≤ denom ε x ^ (2 * p) * (5 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
    have hden_pos : 0 < denom ε x ^ (2 * p) := Real.rpow_pos_of_pos hd_pos _
    calc
      (4 : ℝ) ^ p * ε ^ (2 * p) / denom ε x ^ (2 * p) * g x
          ≤ (4 : ℝ) ^ p * ε ^ (2 * p) / denom ε x ^ (2 * p) *
              (denom ε x ^ (2 * p) * (5 : ℝ) ^ M) :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      _ = (4 : ℝ) ^ p * (5 : ℝ) ^ M * ε ^ (2 * p) := by
        field_simp [ne_of_gt hden_pos]
  have hRHS_int_le :
      (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ≤ K * ε ^ (2 * p) := by
    have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => (4 : ℝ) ^ p * (5 : ℝ) ^ M * ε ^ (2 * p))
        disk :=
      integrableOn_const hdisk_fin.ne
    have hmono := setIntegral_mono_on hRHS_int hconst_int disk_measurable hRHS_pt
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hvol : (volume disk).toReal ≤ 16 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top volume_disk_le
      simpa using this
    calc
      (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|)
          ≤ (volume disk).toReal * ((4 : ℝ) ^ p * (5 : ℝ) ^ M * ε ^ (2 * p)) := hmono
      _ ≤ 16 * ((4 : ℝ) ^ p * (5 : ℝ) ^ M * ε ^ (2 * p)) :=
        mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = K * ε ^ (2 * p) := by dsimp only [K]; ring
  have hint_nonneg : 0 ≤ ∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x| :=
    setIntegral_nonneg disk_measurable (fun x _ => by positivity)
  have h1 : (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p) ≤
      (K * ε ^ (2 * p)) ^ (1 / p) :=
    Real.rpow_le_rpow hint_nonneg hRHS_int_le (by positivity)
  have h2 : (K * ε ^ (2 * p)) ^ (1 / p) = K ^ (1 / p) * ε ^ 2 := by
    rw [Real.mul_rpow hKpos.le (by positivity), ← Real.rpow_mul hε_pos.le]
    have hp0 : p ≠ 0 := by linarith
    have hexp : 2 * p * (1 / p) = (2 : ℝ) := by field_simp
    rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hKpow : K ^ (1 / p) ≤ K := by
    have h1p : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
    simpa using Real.rpow_le_rpow_of_exponent_le hKge1 h1p
  calc
    (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p)
        ≤ K ^ (1 / p) * ε ^ 2 := h2 ▸ h1
    _ ≤ K * ε ^ 2 := mul_le_mul_of_nonneg_right hKpow (by positivity)

private lemma lhs_norm_ge {p ε : ℝ} {M : ℕ} (hp : 1 ≤ p)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    (3 / 98 : ℝ) ≤
      (∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |(x.1 ^ 2 + x.2 ^ 2) ^ M|) ^ (1 / p) := by
  let g : ℝ × ℝ → ℝ := fun x => (x.1 ^ 2 + x.2 ^ 2) ^ M
  have hg_cont : Continuous g :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).pow M
  have hD1_smooth : ContDiff ℝ (⊤ : WithTop ℕ∞) (fderiv ℝ (uEps ε)) :=
    (contDiff_uEps hε_pos).fderiv_right (m := (⊤ : WithTop ℕ∞)) (by simp)
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ (uEps ε))) :=
    hD1_smooth.continuous_fderiv (by simp)
  have hnorm_cont : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖) :=
    (@Continuous.norm (ℝ × ℝ) (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) _ _ _) hD2_cont
  have hpow_cont := hnorm_cont.rpow_const (fun _ => Or.inr (show 0 ≤ p by linarith))
  have hLHS_cont : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) :=
    hpow_cont.mul hg_cont.abs
  have hLHS_int : IntegrableOn (fun x => ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) disk :=
    (hLHS_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      disk_subset_box
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 : ℝ) (3 / 2)
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_pt : ∀ x ∈ Q,
      (6 / 49 : ℝ) ^ p ≤ ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x| := by
    intro x hx
    rcases hx with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    have hr2_ge1 : 1 ≤ x.1 ^ 2 + x.2 ^ 2 := by nlinarith
    have hg_ge1 : 1 ≤ |g x| := by
      rw [abs_of_nonneg (pow_nonneg (by positivity) M)]
      exact one_le_pow₀ hr2_ge1
    have hd11_eq := (second_deriv_uEps hε_pos x).1
    have hd11_ge : (6 / 49 : ℝ) ≤ fderiv ℝ (fderiv ℝ (uEps ε)) x (1, 0) (1, 0) := by
      rw [hd11_eq]
      have hnum : (3 / 2 : ℝ) ≤ 2 * (x.2 ^ 2 - x.1 ^ 2 + ε ^ 2) := by nlinarith
      have hden_pos : 0 < (denom ε x) ^ 2 := pow_pos (denom_pos hε_pos x) 2
      have hden_le : (denom ε x) ^ 2 ≤ 49 / 4 := by
        have hd_le : denom ε x ≤ 7 / 2 := by nlinarith
        nlinarith [denom_pos hε_pos x]
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      nlinarith
    have hnorm_ge : (6 / 49 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ := by
      calc
        (6 / 49 : ℝ) ≤ fderiv ℝ (fderiv ℝ (uEps ε)) x (1, 0) (1, 0) := hd11_ge
        _ ≤ |fderiv ℝ (fderiv ℝ (uEps ε)) x (1, 0) (1, 0)| := le_abs_self _
        _ ≤ ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ := abs_d11_le_opNorm (uEps ε) x
    have hpow_ge : (6 / 49 : ℝ) ^ p ≤ ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p :=
      Real.rpow_le_rpow (by norm_num) hnorm_ge (by linarith)
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 49) p]
  have hLHS_int_ge :
      (1 / 4 : ℝ) * (6 / 49 : ℝ) ^ p ≤
        ∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x| := by
    have hQ_fin : volume Q < ⊤ := by rw [volume_Q_eq]; exact ENNReal.ofReal_lt_top
    have hconst_Q : IntegrableOn (fun _ : ℝ × ℝ => (6 / 49 : ℝ) ^ p) Q :=
      integrableOn_const hQ_fin.ne
    have h1 := setIntegral_mono_on hconst_Q (hLHS_int.mono_set Q_subset_disk) hQ_meas hQ_pt
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_Q_eq,
      ENNReal.toReal_ofReal (by norm_num)] at h1
    have h2 : (∫ x in Q, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) ≤
        ∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x| :=
      setIntegral_mono_set hLHS_int
        (ae_of_all _ fun x => by positivity)
        Q_subset_disk.eventuallyLE
    exact h1.trans h2
  have h1 : ((1 / 4 : ℝ) * (6 / 49 : ℝ) ^ p) ^ (1 / p) ≤
      (∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity) hLHS_int_ge (by positivity)
  have h2 : ((1 / 4 : ℝ) * (6 / 49 : ℝ) ^ p) ^ (1 / p) =
      (1 / 4 : ℝ) ^ (1 / p) * (6 / 49 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]
    have hp0 : p ≠ 0 := by linarith
    rw [mul_one_div_cancel hp0, Real.rpow_one]
  have hquarter : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / p) := by
    have h1p : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) h1p
  calc
    (3 / 98 : ℝ) = (1 / 4 : ℝ) * (6 / 49 : ℝ) := by norm_num
    _ ≤ (1 / 4 : ℝ) ^ (1 / p) * (6 / 49 : ℝ) := mul_le_mul_of_nonneg_right hquarter (by norm_num)
    _ = ((1 / 4 : ℝ) * (6 / 49 : ℝ) ^ p) ^ (1 / p) := h2.symm
    _ ≤ (∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) ^ (1 / p) := h1

end MO418343

theorem OMA.solution : type_of% @OMA.S_mo_418343.main := by
  intro p hp
  let M : ℕ := Nat.ceil (2 * p)
  have hMp : 2 * p ≤ (M : ℝ) := Nat.le_ceil (2 * p)
  let g : ℝ × ℝ → ℝ := fun x => (x.1 ^ 2 + x.2 ^ 2) ^ M
  have hg_smooth : ContDiff ℝ ⊤ g :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow M
  have hg_pos : ∀ x : ℝ × ℝ, x ≠ 0 → 0 < g x := by
    intro x hx
    have hsum : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have h2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact hx (Prod.ext h1 h2)
    exact pow_pos hsum M
  refine ⟨g, hg_smooth, hg_pos, fun C => ?_⟩
  let K : ℝ := 16 * (5 : ℝ) ^ M * (4 : ℝ) ^ p
  have hKpos : 0 < K := by positivity
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hCC' : C ≤ C' := le_max_left C 0
  let ε : ℝ := min 1 (1 / (100 * (C' + 1) * K))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_small : ε ≤ 1 / (100 * (C' + 1) * K) := min_le_right _ _
  refine ⟨uEps ε, contDiff_uEps hε_pos, fun x hx => uEps_boundary hε_pos hx, ?_⟩
  have hRHS_nonneg : 0 ≤ (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p) :=
    Real.rpow_nonneg (setIntegral_nonneg disk_measurable (fun x _ => by positivity)) _
  have hRHS_le : (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p) ≤ K * ε ^ 2 :=
    rhs_norm_le hp hMp hε_pos hε_le1
  have hLHS_ge : (3 / 98 : ℝ) ≤
      (∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) ^ (1 / p) :=
    lhs_norm_ge hp hε_pos hε_le1
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hKε : (C' + 1) * (K * ε) ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_left hε_small (show 0 ≤ (C' + 1) * K by positivity)
    have hsimp : (C' + 1) * K * (1 / (100 * (C' + 1) * K)) = 1 / 100 := by field_simp
    linarith
  calc
    C * (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p)
        ≤ C' * (∫ x in disk, |laplacian (uEps ε) x| ^ p * |g x|) ^ (1 / p) :=
      mul_le_mul_of_nonneg_right hCC' hRHS_nonneg
    _ ≤ C' * (K * ε ^ 2) := mul_le_mul_of_nonneg_left hRHS_le hC'
    _ ≤ C' * (K * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεsq hKpos.le) hC'
    _ ≤ (C' + 1) * (K * ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / 100 := hKε
    _ < 3 / 98 := by norm_num
    _ ≤ (∫ x in disk, ‖fderiv ℝ (fderiv ℝ (uEps ε)) x‖ ^ p * |g x|) ^ (1 / p) := hLHS_ge
