import OMAStatements.S_arxiv_2302_12644

-- Credit: @pankajarm (maha2)
-- Disproof of uniqueness of I-divergence autoconvolution minimizers (arXiv:2302.12644)
-- At n = 4 with y = ![1, 0, M, 0, 0] for the IVT crossing M ∈ [2, 8],
-- two distinct signals ![a₁, 0, s₁, 0, 0] and ![a₂, s₂, 0, 0, 0] both achieve the global minimum.

namespace OMA.P_arxiv_2302_12644

open OMA.S_arxiv_2302_12644

private lemma auto_0 (x : Fin 5 → ℝ) :
    autoconvolution x 0 = x 0 ^ 2 := by
  rw [autoconvolution, Fin.sum_univ_five]
  simp only [
    if_pos (by decide : (0 : Fin 5) ≤ 0),
    if_neg (by decide : ¬ ((1 : Fin 5) ≤ 0)),
    if_neg (by decide : ¬ ((2 : Fin 5) ≤ 0)),
    if_neg (by decide : ¬ ((3 : Fin 5) ≤ 0)),
    if_neg (by decide : ¬ ((4 : Fin 5) ≤ 0)),
    show (0 : Fin 5) - 0 = 0 from rfl]
  ring

private lemma auto_1 (x : Fin 5 → ℝ) :
    autoconvolution x 1 = 2 * x 0 * x 1 := by
  rw [autoconvolution, Fin.sum_univ_five]
  simp only [
    if_pos (by decide : (0 : Fin 5) ≤ 1),
    if_pos (by decide : (1 : Fin 5) ≤ 1),
    if_neg (by decide : ¬ ((2 : Fin 5) ≤ 1)),
    if_neg (by decide : ¬ ((3 : Fin 5) ≤ 1)),
    if_neg (by decide : ¬ ((4 : Fin 5) ≤ 1)),
    show (1 : Fin 5) - 0 = 1 from rfl,
    show (1 : Fin 5) - 1 = 0 from rfl]
  ring

private lemma auto_2 (x : Fin 5 → ℝ) :
    autoconvolution x 2 = 2 * x 0 * x 2 + x 1 ^ 2 := by
  rw [autoconvolution, Fin.sum_univ_five]
  simp only [
    if_pos (by decide : (0 : Fin 5) ≤ 2),
    if_pos (by decide : (1 : Fin 5) ≤ 2),
    if_pos (by decide : (2 : Fin 5) ≤ 2),
    if_neg (by decide : ¬ ((3 : Fin 5) ≤ 2)),
    if_neg (by decide : ¬ ((4 : Fin 5) ≤ 2)),
    show (2 : Fin 5) - 0 = 2 from rfl,
    show (2 : Fin 5) - 1 = 1 from rfl,
    show (2 : Fin 5) - 2 = 0 from rfl]
  ring

private lemma auto_3 (x : Fin 5 → ℝ) :
    autoconvolution x 3 = 2 * x 0 * x 3 + 2 * x 1 * x 2 := by
  rw [autoconvolution, Fin.sum_univ_five]
  simp only [
    if_pos (by decide : (0 : Fin 5) ≤ 3),
    if_pos (by decide : (1 : Fin 5) ≤ 3),
    if_pos (by decide : (2 : Fin 5) ≤ 3),
    if_pos (by decide : (3 : Fin 5) ≤ 3),
    if_neg (by decide : ¬ ((4 : Fin 5) ≤ 3)),
    show (3 : Fin 5) - 0 = 3 from rfl,
    show (3 : Fin 5) - 1 = 2 from rfl,
    show (3 : Fin 5) - 2 = 1 from rfl,
    show (3 : Fin 5) - 3 = 0 from rfl]
  ring

private lemma auto_4 (x : Fin 5 → ℝ) :
    autoconvolution x 4 = 2 * x 0 * x 4 + 2 * x 1 * x 3 + x 2 ^ 2 := by
  rw [autoconvolution, Fin.sum_univ_five]
  simp only [
    if_pos (by decide : (0 : Fin 5) ≤ 4),
    if_pos (by decide : (1 : Fin 5) ≤ 4),
    if_pos (by decide : (2 : Fin 5) ≤ 4),
    if_pos (by decide : (3 : Fin 5) ≤ 4),
    if_pos (by decide : (4 : Fin 5) ≤ 4),
    show (4 : Fin 5) - 0 = 4 from rfl,
    show (4 : Fin 5) - 1 = 3 from rfl,
    show (4 : Fin 5) - 2 = 2 from rfl,
    show (4 : Fin 5) - 3 = 1 from rfl,
    show (4 : Fin 5) - 4 = 0 from rfl]
  ring

/-- Exact closed-form lower bound for Branch 1: `b = 0, c = s`. -/
private noncomputable def g1 (M : ℝ) : ℝ :=
  (2 + M) * Real.log 2 + (1 + M) * Real.log (1 + M) - (2 + M) * Real.log (2 + M)

/-- Exact closed-form lower bound for Branch 2: `b = s, c = 0`. -/
private noncomputable def g2 (M : ℝ) : ℝ :=
  (1 + M) * Real.log (1 + M) - M * Real.log M

private lemma branch1_lower {M a s : ℝ} (hM : 0 < M) (ha : 0 < a) (hs : 0 < s) :
    g1 M ≤ Real.log (1 / a ^ 2) - 1 + M * Real.log (M / (2 * a * s)) - M + (a + s) ^ 2 := by
  set u := a + s with hu_def
  have hu : 0 < u := by linarith
  have h1M : 0 < 1 + M := by linarith
  have h2M : 0 < 2 + M := by linarith
  have hlog1 : Real.log (u ^ 2 / (1 + M)) ≤ u ^ 2 / (1 + M) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log (2 * (1 + M) * a / ((2 + M) * u)) ≤
      2 * (1 + M) * a / ((2 + M) * u) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog3 : Real.log (2 * (1 + M) * s / (M * u)) ≤
      2 * (1 + M) * s / (M * u) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : (1 + M) * Real.log (u ^ 2 / (1 + M)) ≤ u ^ 2 - (1 + M) := by
    have h := mul_le_mul_of_nonneg_left hlog1 h1M.le
    have hmul : (1 + M) * (u ^ 2 / (1 + M) - 1) = u ^ 2 - (1 + M) := by field_simp [h1M.ne']
    linarith
  have hm2 : (2 + M) * Real.log (2 * (1 + M) * a / ((2 + M) * u)) ≤
      2 * (1 + M) * a / u - (2 + M) := by
    have h := mul_le_mul_of_nonneg_left hlog2 h2M.le
    have hmul : (2 + M) * (2 * (1 + M) * a / ((2 + M) * u) - 1) =
        2 * (1 + M) * a / u - (2 + M) := by field_simp [h2M.ne', hu.ne']
    linarith
  have hm3 : M * Real.log (2 * (1 + M) * s / (M * u)) ≤
      2 * (1 + M) * s / u - M := by
    have h := mul_le_mul_of_nonneg_left hlog3 hM.le
    have hmul : M * (2 * (1 + M) * s / (M * u) - 1) =
        2 * (1 + M) * s / u - M := by field_simp [hM.ne', hu.ne']
    linarith
  have hsum_rhs : (2 * (1 + M) * a / u - (2 + M)) + (2 * (1 + M) * s / u - M) = 0 := by
    have : a + s = u := hu_def.symm
    field_simp [hu.ne']
    nlinarith
  have hlog_eq :
      Real.log (1 / a ^ 2) - 1 + M * Real.log (M / (2 * a * s)) - M + u ^ 2 - g1 M =
      (u ^ 2 - (1 + M) - (1 + M) * Real.log (u ^ 2 / (1 + M))) -
      (2 + M) * Real.log (2 * (1 + M) * a / ((2 + M) * u)) -
      M * Real.log (2 * (1 + M) * s / (M * u)) := by
    unfold g1
    rw [Real.log_div one_ne_zero (pow_ne_zero 2 ha.ne'), Real.log_one, Real.log_pow,
      Real.log_div hM.ne' (by positivity : (2 * a * s) ≠ 0),
      Real.log_mul (by positivity : (2 * a) ≠ 0) hs.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne',
      Real.log_div (pow_ne_zero 2 hu.ne') h1M.ne', Real.log_pow,
      Real.log_div (by positivity : 2 * (1 + M) * a ≠ 0) (by positivity : (2 + M) * u ≠ 0),
      Real.log_mul (by positivity : 2 * (1 + M) ≠ 0) ha.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1M.ne',
      Real.log_mul h2M.ne' hu.ne',
      Real.log_div (by positivity : 2 * (1 + M) * s ≠ 0) (by positivity : M * u ≠ 0),
      Real.log_mul (by positivity : 2 * (1 + M) ≠ 0) hs.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1M.ne',
      Real.log_mul hM.ne' hu.ne']
    push_cast
    ring
  linarith

private lemma branch2_lower {M a s : ℝ} (hM : 0 < M) (ha : 0 < a) (hs : 0 < s) :
    g2 M ≤ Real.log (1 / a ^ 2) - 1 + M * Real.log (M / s ^ 2) - M + (a + s) ^ 2 := by
  set u := a + s with hu_def
  have hu : 0 < u := by linarith
  have h1M : 0 < 1 + M := by linarith
  have hlog1 : Real.log (u ^ 2 / (1 + M)) ≤ u ^ 2 / (1 + M) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2 : Real.log ((1 + M) * a / u) ≤ (1 + M) * a / u - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog3 : Real.log ((1 + M) * s / (M * u)) ≤ (1 + M) * s / (M * u) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : (1 + M) * Real.log (u ^ 2 / (1 + M)) ≤ u ^ 2 - (1 + M) := by
    have h := mul_le_mul_of_nonneg_left hlog1 h1M.le
    have hmul : (1 + M) * (u ^ 2 / (1 + M) - 1) = u ^ 2 - (1 + M) := by field_simp [h1M.ne']
    linarith
  have hm2 : 2 * Real.log ((1 + M) * a / u) ≤ 2 * (1 + M) * a / u - 2 := by
    have h : 2 * ((1 + M) * a / u - 1) = 2 * (1 + M) * a / u - 2 := by ring
    linarith
  have hm3 : 2 * M * Real.log ((1 + M) * s / (M * u)) ≤ 2 * (1 + M) * s / u - 2 * M := by
    have h := mul_le_mul_of_nonneg_left hlog3 (by positivity : 0 ≤ 2 * M)
    have hmul : 2 * M * ((1 + M) * s / (M * u) - 1) = 2 * (1 + M) * s / u - 2 * M := by
      field_simp [hM.ne', hu.ne']
    linarith
  have hsum_rhs : (2 * (1 + M) * a / u - 2) + (2 * (1 + M) * s / u - 2 * M) = 0 := by
    have : a + s = u := hu_def.symm
    field_simp [hu.ne']
    nlinarith
  have hlog_eq :
      Real.log (1 / a ^ 2) - 1 + M * Real.log (M / s ^ 2) - M + u ^ 2 - g2 M =
      (u ^ 2 - (1 + M) - (1 + M) * Real.log (u ^ 2 / (1 + M))) -
      2 * Real.log ((1 + M) * a / u) -
      2 * M * Real.log ((1 + M) * s / (M * u)) := by
    unfold g2
    rw [Real.log_div one_ne_zero (pow_ne_zero 2 ha.ne'), Real.log_one, Real.log_pow,
      Real.log_div hM.ne' (pow_ne_zero 2 hs.ne'), Real.log_pow,
      Real.log_div (pow_ne_zero 2 hu.ne') h1M.ne', Real.log_pow,
      Real.log_div (by positivity : (1 + M) * a ≠ 0) hu.ne',
      Real.log_mul h1M.ne' ha.ne',
      Real.log_div (by positivity : (1 + M) * s ≠ 0) (by positivity : M * u ≠ 0),
      Real.log_mul h1M.ne' hs.ne',
      Real.log_mul hM.ne' hu.ne']
    push_cast
    ring
  linarith

private lemma exists_crossing_M : ∃ M : ℝ, 2 ≤ M ∧ M ≤ 8 ∧ g1 M = g2 M := by
  let Δ : ℝ → ℝ := fun M => M * Real.log M + (2 + M) * Real.log (2 / (2 + M))
  have hΔ_eq : ∀ M : ℝ, 0 < M → Δ M = g1 M - g2 M := by
    intro M hM
    have h2M : 0 < 2 + M := by linarith
    dsimp only [Δ, g1, g2]
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) h2M.ne']
    ring
  have hcont : ContinuousOn Δ (Set.Icc (2 : ℝ) 8) := by
    refine ContinuousOn.add ?_ ?_
    · exact continuousOn_id.mul (continuousOn_id.log fun M hM => by dsimp; linarith [hM.1])
    · refine (continuousOn_const.add continuousOn_id).mul ?_
      refine (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun M hM => by dsimp; linarith [hM.1]).log fun M hM => ?_
      dsimp
      have h2M : 0 < 2 + M := by linarith [hM.1]
      positivity
  have hΔ2 : Δ 2 ≤ 0 := by
    dsimp only [Δ]
    have hdiv : (2 : ℝ) / (2 + 2) = (2 : ℝ)⁻¹ := by norm_num
    rw [hdiv, Real.log_inv]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hΔ8 : 0 ≤ Δ 8 := by
    dsimp only [Δ]
    have hpow : (8 : ℝ) * Real.log 8 + (2 + 8) * Real.log (2 / (2 + 8)) =
        Real.log ((8 : ℝ) ^ 8 * ((2 : ℝ) / 10) ^ 10) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      norm_num
    rw [hpow]
    exact le_of_lt (Real.log_pos (by norm_num))
  obtain ⟨M, hM_mem, hΔM⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 8) hcont ⟨hΔ2, hΔ8⟩
  have hMpos : 0 < M := by linarith [hM_mem.1]
  refine ⟨M, hM_mem.1, hM_mem.2, ?_⟩
  have h := hΔ_eq M hMpos
  linarith

private lemma div_eval_y {M : ℝ} (z : Fin 5 → ℝ) :
    divergence ![1, 0, M, 0, 0] z =
      Real.log (1 / z 0 ^ 2) - 1 + M * Real.log (M / (2 * z 0 * z 2 + z 1 ^ 2)) - M +
      (z 0 + z 1 + z 2) ^ 2 + (2 * z 0 * z 3 + 2 * z 0 * z 4 + 2 * z 1 * z 3) := by
  rw [divergence, Fin.sum_univ_five]
  change (1 * Real.log (1 / autoconvolution z 0) - 1 + autoconvolution z 0) +
    (0 * Real.log (0 / autoconvolution z 1) - 0 + autoconvolution z 1) +
    (M * Real.log (M / autoconvolution z 2) - M + autoconvolution z 2) +
    (0 * Real.log (0 / autoconvolution z 3) - 0 + autoconvolution z 3) +
    (0 * Real.log (0 / autoconvolution z 4) - 0 + autoconvolution z 4) = _
  rw [auto_0, auto_1, auto_2, auto_3, auto_4]
  ring

private lemma exists_two_minimizers :
    ∃ (y : Fin 5 → ℝ), (∀ i, 0 ≤ y i) ∧ 0 < y 0 ∧ ¬ (minimizers y).Subsingleton := by
  obtain ⟨M, hM2, _, hgEq⟩ := exists_crossing_M
  have hM : 0 < M := by linarith
  have h1M : 0 < 1 + M := by linarith
  have h2M : 0 < 2 + M := by linarith
  let y : Fin 5 → ℝ := ![1, 0, M, 0, 0]
  have hy_nonneg : ∀ i, 0 ≤ y i := by
    intro i
    fin_cases i <;> simp [y] <;> linarith
  have hy0 : 0 < y 0 := by simp [y]
  let sq : ℝ := Real.sqrt (1 + M)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr h1M
  have hsq_sq : sq ^ 2 = 1 + M := Real.sq_sqrt h1M.le
  let a1 : ℝ := (2 + M) / (2 * sq)
  let s1 : ℝ := M / (2 * sq)
  let a2 : ℝ := 1 / sq
  let s2 : ℝ := M / sq
  have ha1 : 0 < a1 := by positivity
  have hs1 : 0 < s1 := by positivity
  have ha2 : 0 < a2 := by positivity
  have hs2 : 0 < s2 := by positivity
  let x1 : Fin 5 → ℝ := ![a1, 0, s1, 0, 0]
  let x2 : Fin 5 → ℝ := ![a2, s2, 0, 0, 0]
  have hx1_adm : admissible y x1 := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x1] <;> linarith
    · intro i hyi
      fin_cases i
      · change 0 < autoconvolution x1 0; rw [auto_0]; simp [x1]; positivity
      · exfalso; simp [y] at hyi
      · change 0 < autoconvolution x1 2; rw [auto_2]; simp [x1]; positivity
      · exfalso; simp [y] at hyi
      · exfalso; simp [y] at hyi
  have hx2_adm : admissible y x2 := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x2] <;> linarith
    · intro i hyi
      fin_cases i
      · change 0 < autoconvolution x2 0; rw [auto_0]; simp [x2]; positivity
      · exfalso; simp [y] at hyi
      · change 0 < autoconvolution x2 2; rw [auto_2]; simp [x2]; positivity
      · exfalso; simp [y] at hyi
      · exfalso; simp [y] at hyi
  have hdiv_x1 : divergence y x1 = g1 M := by
    rw [show y = ![1, 0, M, 0, 0] from rfl, div_eval_y]
    have h0 : x1 0 = a1 := rfl
    have h1 : x1 1 = 0 := rfl
    have h2 : x1 2 = s1 := rfl
    have h3 : x1 3 = 0 := rfl
    have h4 : x1 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    have hsum : a1 + 0 + s1 = sq := by
      dsimp only [a1, s1]
      field_simp [hsq_pos.ne']
      linarith [hsq_sq]
    have hq1 : 1 / a1 ^ 2 = 4 * (1 + M) / (2 + M) ^ 2 := by
      dsimp only [a1]
      field_simp [hsq_pos.ne', h2M.ne']
      rw [hsq_sq]; ring
    have hq2 : M / (2 * a1 * s1 + 0 ^ 2) = 2 * (1 + M) / (2 + M) := by
      dsimp only [a1, s1]
      field_simp [hsq_pos.ne', h2M.ne', hM.ne']
      rw [hsq_sq]; ring
    rw [hsum, hsq_sq, hq1, hq2]
    unfold g1
    rw [Real.log_div (by positivity : 4 * (1 + M) ≠ 0) (pow_ne_zero 2 h2M.ne'),
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) h1M.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow,
      Real.log_div (by positivity : 2 * (1 + M) ≠ 0) h2M.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1M.ne']
    push_cast
    ring
  have hdiv_x2 : divergence y x2 = g2 M := by
    rw [show y = ![1, 0, M, 0, 0] from rfl, div_eval_y]
    have h0 : x2 0 = a2 := rfl
    have h1 : x2 1 = s2 := rfl
    have h2 : x2 2 = 0 := rfl
    have h3 : x2 3 = 0 := rfl
    have h4 : x2 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    have hsum : a2 + s2 + 0 = sq := by
      dsimp only [a2, s2]
      field_simp [hsq_pos.ne']
      linarith [hsq_sq]
    have hq1 : 1 / a2 ^ 2 = 1 + M := by
      dsimp only [a2]
      field_simp [hsq_pos.ne']
      linarith [hsq_sq]
    have hq2 : M / (2 * a2 * 0 + s2 ^ 2) = (1 + M) / M := by
      dsimp only [a2, s2]
      field_simp [hsq_pos.ne', hM.ne']
      rw [hsq_sq]; ring
    rw [hsum, hsq_sq, hq1, hq2]
    unfold g2
    rw [Real.log_div h1M.ne' hM.ne']
    ring
  have hlower : ∀ z, admissible y z → g1 M ≤ divergence y z := by
    intro z hz
    have hzn : ∀ i, 0 ≤ z i := hz.1
    have hz0_pos : 0 < z 0 := by
      have h := hz.2 0 hy0
      rw [auto_0] at h
      rcases lt_or_eq_of_le (hzn 0) with hlt | heq
      · exact hlt
      · rw [← heq] at h; norm_num at h
    have hconv2_pos : 0 < 2 * z 0 * z 2 + z 1 ^ 2 := by
      have h := hz.2 2 (by simp [y]; exact hM)
      rwa [auto_2] at h
    set s := z 1 + z 2 with hs_def
    have hs_pos : 0 < s := by
      have h1 := hzn 1
      have h2 := hzn 2
      by_contra hnot
      have hs0 : s = 0 := by linarith
      have hz1 : z 1 = 0 := by linarith
      have hz2 : z 2 = 0 := by linarith
      rw [hz1, hz2] at hconv2_pos
      linarith
    have htail : 0 ≤ 2 * z 0 * z 3 + 2 * z 0 * z 4 + 2 * z 1 * z 3 := by
      have h0 := hzn 0; have h1 := hzn 1; have h3 := hzn 3; have h4 := hzn 4
      positivity
    rw [show y = ![1, 0, M, 0, 0] from rfl, div_eval_y]
    have hsum_eq : z 0 + z 1 + z 2 = z 0 + s := by linarith
    rw [hsum_eq]
    by_cases hcmp : s ≤ 2 * z 0
    · have hle : 2 * z 0 * z 2 + z 1 ^ 2 ≤ 2 * z 0 * s := by
        have h1 : 0 ≤ z 1 := hzn 1
        have h2 : 0 ≤ z 2 := hzn 2
        have hdiff : 2 * z 0 * s - (2 * z 0 * z 2 + z 1 ^ 2) = z 1 * (2 * z 0 - z 1) := by
          rw [hs_def]; ring
        have hfac : 0 ≤ 2 * z 0 - z 1 := by linarith
        have hprod : 0 ≤ z 1 * (2 * z 0 - z 1) := mul_nonneg h1 hfac
        linarith
      have hlog : Real.log (M / (2 * z 0 * s)) ≤ Real.log (M / (2 * z 0 * z 2 + z 1 ^ 2)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hM.le hconv2_pos hle)
      have hmlog := mul_le_mul_of_nonneg_left hlog hM.le
      have hb1 := branch1_lower hM hz0_pos hs_pos
      linarith
    · have hle : 2 * z 0 * z 2 + z 1 ^ 2 ≤ s ^ 2 := by
        have h1 : 0 ≤ z 1 := hzn 1
        have h2 : 0 ≤ z 2 := hzn 2
        have hdiff : s ^ 2 - (2 * z 0 * z 2 + z 1 ^ 2) = z 2 * (s - 2 * z 0) + z 1 * z 2 := by
          rw [hs_def]; ring
        have hfac : 0 ≤ s - 2 * z 0 := by linarith
        have hprod1 : 0 ≤ z 2 * (s - 2 * z 0) := mul_nonneg h2 hfac
        have hprod2 : 0 ≤ z 1 * z 2 := mul_nonneg h1 h2
        linarith
      have hlog : Real.log (M / s ^ 2) ≤ Real.log (M / (2 * z 0 * z 2 + z 1 ^ 2)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hM.le hconv2_pos hle)
      have hmlog := mul_le_mul_of_nonneg_left hlog hM.le
      have hb2 := branch2_lower hM hz0_pos hs_pos
      linarith
  have hx1_min : x1 ∈ minimizers y := ⟨hx1_adm, fun z hz => hdiv_x1 ▸ hlower z hz⟩
  have hx2_min : x2 ∈ minimizers y := ⟨hx2_adm, fun z hz => by rw [hdiv_x2, ← hgEq]; exact hlower z hz⟩
  have hne : x1 ≠ x2 := by
    intro heq
    have h1 := congr_fun heq 1
    change (0 : ℝ) = s2 at h1
    linarith
  refine ⟨y, hy_nonneg, hy0, fun hsub => hne (hsub hx1_min hx2_min)⟩

end OMA.P_arxiv_2302_12644

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2302_12644.main) := by
  intro hmain
  obtain ⟨y, hy_nonneg, hy0, hnot⟩ := OMA.P_arxiv_2302_12644.exists_two_minimizers
  exact hnot (hmain 4 y hy_nonneg hy0)
