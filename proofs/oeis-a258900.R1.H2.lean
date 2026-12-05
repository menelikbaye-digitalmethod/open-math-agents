import OMAReductions.R_oeis_a258900_R1

/-!
# Proof of `OMA.R_oeis_a258900_R1.H2` (Local cusp regularity for OEIS A258900)
-/

namespace OEIS_A258900_H2

open Filter Topology Metric Complex PowerSeries
open scoped BigOperators

section SectionA

noncomputable def R_val : ℝ := Real.pi / (2 * Real.sqrt 2)
noncomputable def d_val : ℝ := 3 * R_val / 4

lemma R_pos : 0 < R_val := by
  unfold R_val
  positivity

lemma d_pos : 0 < d_val := by
  unfold d_val
  have := R_pos
  linarith

noncomputable def F_antideriv (t : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt 2)) *
      Real.log ((t ^ 2 + Real.sqrt 2 * t + 1) / (t ^ 2 - Real.sqrt 2 * t + 1)) +
    (1 / (2 * Real.sqrt 2)) *
      (Real.arctan (Real.sqrt 2 * t + 1) + Real.arctan (Real.sqrt 2 * t - 1))

private lemma quad_pos_add (t : ℝ) : 0 < t ^ 2 + Real.sqrt 2 * t + 1 := by
  have h : (t + Real.sqrt 2 / 2) ^ 2 + 1 / 2 = t ^ 2 + Real.sqrt 2 * t + 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith [hs]
  nlinarith [sq_nonneg (t + Real.sqrt 2 / 2)]

private lemma quad_pos_sub (t : ℝ) : 0 < t ^ 2 - Real.sqrt 2 * t + 1 := by
  have h : (t - Real.sqrt 2 / 2) ^ 2 + 1 / 2 = t ^ 2 - Real.sqrt 2 * t + 1 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    linarith [hs]
  nlinarith [sq_nonneg (t - Real.sqrt 2 / 2)]

lemma F_antideriv_zero : F_antideriv 0 = 0 := by
  unfold F_antideriv
  simp [Real.arctan_neg]

lemma hasDerivAt_F_antideriv (t : ℝ) : HasDerivAt F_antideriv (1 / (1 + t ^ 4)) t := by
  have hp : 0 < t ^ 2 + Real.sqrt 2 * t + 1 := quad_pos_add t
  have hm : 0 < t ^ 2 - Real.sqrt 2 * t + 1 := quad_pos_sub t
  have h_num : HasDerivAt (fun x : ℝ => x ^ 2 + Real.sqrt 2 * x + 1) (2 * t + Real.sqrt 2) t := by
    simpa using (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul (Real.sqrt 2))).add_const 1)
  have h_den : HasDerivAt (fun x : ℝ => x ^ 2 - Real.sqrt 2 * x + 1) (2 * t - Real.sqrt 2) t := by
    simpa using (((hasDerivAt_pow 2 t).sub ((hasDerivAt_id t).const_mul (Real.sqrt 2))).add_const 1)
  have h_log1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + Real.sqrt 2 * x + 1))
      ((2 * t + Real.sqrt 2) / (t ^ 2 + Real.sqrt 2 * t + 1)) t :=
    (h_num.log hp.ne')
  have h_log2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 - Real.sqrt 2 * x + 1))
      ((2 * t - Real.sqrt 2) / (t ^ 2 - Real.sqrt 2 * t + 1)) t :=
    (h_den.log hm.ne')
  have h_at1 : HasDerivAt (fun x : ℝ => Real.arctan (Real.sqrt 2 * x + 1))
      (Real.sqrt 2 / (1 + (Real.sqrt 2 * t + 1) ^ 2)) t := by
    have hlin : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x + 1) (Real.sqrt 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.sqrt 2)).add_const 1
    simpa [div_eq_mul_inv, mul_comm] using hlin.arctan
  have h_at2 : HasDerivAt (fun x : ℝ => Real.arctan (Real.sqrt 2 * x - 1))
      (Real.sqrt 2 / (1 + (Real.sqrt 2 * t - 1) ^ 2)) t := by
    have hlin : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x - 1) (Real.sqrt 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.sqrt 2)).sub_const 1
    simpa [div_eq_mul_inv, mul_comm] using hlin.arctan
  have h_comb : HasDerivAt
      (fun x : ℝ => (1 / (4 * Real.sqrt 2)) *
          (Real.log (x ^ 2 + Real.sqrt 2 * x + 1) - Real.log (x ^ 2 - Real.sqrt 2 * x + 1)) +
        (1 / (2 * Real.sqrt 2)) *
          (Real.arctan (Real.sqrt 2 * x + 1) + Real.arctan (Real.sqrt 2 * x - 1)))
      ((1 / (4 * Real.sqrt 2)) *
          ((2 * t + Real.sqrt 2) / (t ^ 2 + Real.sqrt 2 * t + 1) -
            (2 * t - Real.sqrt 2) / (t ^ 2 - Real.sqrt 2 * t + 1)) +
        (1 / (2 * Real.sqrt 2)) *
          (Real.sqrt 2 / (1 + (Real.sqrt 2 * t + 1) ^ 2) +
            Real.sqrt 2 / (1 + (Real.sqrt 2 * t - 1) ^ 2))) t :=
    ((h_log1.sub h_log2).const_mul _).add ((h_at1.add h_at2).const_mul _)
  have heq : (fun x : ℝ => (1 / (4 * Real.sqrt 2)) *
        (Real.log (x ^ 2 + Real.sqrt 2 * x + 1) - Real.log (x ^ 2 - Real.sqrt 2 * x + 1)) +
      (1 / (2 * Real.sqrt 2)) *
        (Real.arctan (Real.sqrt 2 * x + 1) + Real.arctan (Real.sqrt 2 * x - 1))) = F_antideriv := by
    ext x
    unfold F_antideriv
    rw [Real.log_div (quad_pos_add x).ne' (quad_pos_sub x).ne']
  rw [heq] at h_comb
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have h4 : 1 + t ^ 4 ≠ 0 := by positivity
  have h_id1 : 1 + (Real.sqrt 2 * t + 1) ^ 2 = 2 * (t ^ 2 + Real.sqrt 2 * t + 1) := by
    calc
      1 + (Real.sqrt 2 * t + 1) ^ 2 = Real.sqrt 2 ^ 2 * t ^ 2 + 2 * Real.sqrt 2 * t + 2 := by ring
      _ = 2 * t ^ 2 + 2 * Real.sqrt 2 * t + 2 := by rw [hs]
      _ = 2 * (t ^ 2 + Real.sqrt 2 * t + 1) := by ring
  have h_id2 : 1 + (Real.sqrt 2 * t - 1) ^ 2 = 2 * (t ^ 2 - Real.sqrt 2 * t + 1) := by
    calc
      1 + (Real.sqrt 2 * t - 1) ^ 2 = Real.sqrt 2 ^ 2 * t ^ 2 - 2 * Real.sqrt 2 * t + 2 := by ring
      _ = 2 * t ^ 2 - 2 * Real.sqrt 2 * t + 2 := by rw [hs]
      _ = 2 * (t ^ 2 - Real.sqrt 2 * t + 1) := by ring
  have h_id3 : (t ^ 2 + Real.sqrt 2 * t + 1) * (t ^ 2 - Real.sqrt 2 * t + 1) = 1 + t ^ 4 := by
    calc
      (t ^ 2 + Real.sqrt 2 * t + 1) * (t ^ 2 - Real.sqrt 2 * t + 1)
        = (t ^ 2 + 1) ^ 2 - Real.sqrt 2 ^ 2 * t ^ 2 := by ring
      _ = (t ^ 2 + 1) ^ 2 - 2 * t ^ 2 := by rw [hs]
      _ = 1 + t ^ 4 := by ring
  refine h_comb.congr_deriv ?_
  rw [h_id1, h_id2]
  set q1 := t ^ 2 + Real.sqrt 2 * t + 1
  set q2 := t ^ 2 - Real.sqrt 2 * t + 1
  have hq1 : q1 ≠ 0 := hp.ne'
  have hq2 : q2 ≠ 0 := hm.ne'
  have hnum : (2 * t + Real.sqrt 2) * q2 - (2 * t - Real.sqrt 2) * q1 + Real.sqrt 2 * (q2 + q1) =
      4 * Real.sqrt 2 := by
    dsimp [q1, q2]
    ring
  field_simp [h2, hq1, hq2, h4]
  rw [← h_id3]
  have hmain : ((2 * t + Real.sqrt 2) * q2 - (2 * t - Real.sqrt 2) * q1 +
      Real.sqrt 2 * (q2 + q1)) * (1 + t ^ 4) = 4 * Real.sqrt 2 * (q1 * q2) := by
    rw [hnum, h_id3]
  linarith [hmain]

lemma strictMono_F_antideriv : StrictMono F_antideriv := by
  refine strictMono_of_hasDerivAt_pos hasDerivAt_F_antideriv (fun t => by positivity)

lemma continuous_F_antideriv : Continuous F_antideriv :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_F_antideriv t).continuousAt

lemma tendsto_F_antideriv_atTop : Tendsto F_antideriv atTop (𝓝 R_val) := by
  have h_inv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_inv2 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using h_inv.pow 2
  have h_num : Tendsto (fun t : ℝ => 1 + Real.sqrt 2 * t⁻¹ + (t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.add (h_inv.const_mul (Real.sqrt 2))).add h_inv2)
  have h_den : Tendsto (fun t : ℝ => 1 - Real.sqrt 2 * t⁻¹ + (t ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds.sub (h_inv.const_mul (Real.sqrt 2))).add h_inv2)
  have h_rat : Tendsto (fun t : ℝ => (t ^ 2 + Real.sqrt 2 * t + 1) / (t ^ 2 - Real.sqrt 2 * t + 1))
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℝ => (1 + Real.sqrt 2 * t⁻¹ + (t ^ 2)⁻¹) /
        (1 - Real.sqrt 2 * t⁻¹ + (t ^ 2)⁻¹)) atTop (𝓝 (1 / 1)) :=
      h_num.div h_den (by norm_num)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hq : t ^ 2 - Real.sqrt 2 * t + 1 ≠ 0 := (quad_pos_sub t).ne'
    field_simp [ht0, hq]
  have h_log : Tendsto (fun t : ℝ =>
      Real.log ((t ^ 2 + Real.sqrt 2 * t + 1) / (t ^ 2 - Real.sqrt 2 * t + 1))) atTop (𝓝 0) := by
    change Tendsto (Real.log ∘ fun t : ℝ => (t ^ 2 + Real.sqrt 2 * t + 1) / (t ^ 2 - Real.sqrt 2 * t + 1))
      atTop (𝓝 0)
    simpa [Real.log_one] using (Real.continuousAt_log (by norm_num)).tendsto.comp h_rat
  have h_lin1 : Tendsto (fun t : ℝ => Real.sqrt 2 * t + 1) atTop atTop := by
    exact ((tendsto_id.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have h_lin2 : Tendsto (fun t : ℝ => Real.sqrt 2 * t - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      ((tendsto_id.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have h_at1 : Tendsto (fun t : ℝ => Real.arctan (Real.sqrt 2 * t + 1)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_lin1
  have h_at2 : Tendsto (fun t : ℝ => Real.arctan (Real.sqrt 2 * t - 1)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h_lin2
  have h_tot := ((h_log.const_mul (1 / (4 * Real.sqrt 2))).add
    ((h_at1.add h_at2).const_mul (1 / (2 * Real.sqrt 2))))
  refine h_tot.congr' (Eventually.of_forall fun _ => rfl) |>.trans ?_
  have hr : (1 / (4 * Real.sqrt 2)) * 0 + (1 / (2 * Real.sqrt 2)) * (Real.pi / 2 + Real.pi / 2) = R_val := by
    unfold R_val
    ring
  rw [hr]

lemma F_antideriv_lt_R (t : ℝ) : F_antideriv t < R_val := by
  have hle : F_antideriv t ≤ R_val :=
    ge_of_tendsto tendsto_F_antideriv_atTop (eventually_atTop.2 ⟨t, fun u hu =>
      strictMono_F_antideriv.monotone hu⟩)
  refine lt_of_le_of_ne hle fun heq => ?_
  have h_gt : R_val < F_antideriv (t + 1) := by
    rw [← heq]
    exact strictMono_F_antideriv (by linarith)
  have h_le : F_antideriv (t + 1) ≤ R_val :=
    ge_of_tendsto tendsto_F_antideriv_atTop (eventually_atTop.2 ⟨t + 1, fun u hu =>
      strictMono_F_antideriv.monotone hu⟩)
  linarith

lemma F_antideriv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F_antideriv t := by
  rw [← F_antideriv_zero]
  exact strictMono_F_antideriv.monotone ht

lemma exists_F_antideriv_eq {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    ∃ t : ℝ, 0 ≤ t ∧ F_antideriv t = x := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_F_antideriv_atTop.eventually (eventually_gt_nhds hxR))
  let u : ℝ := max M 1
  have hu : 0 ≤ u := le_trans (by norm_num) (le_max_right M 1)
  have hu_gt : x < F_antideriv u := hM u (le_max_left M 1)
  have hx_mem : x ∈ Set.Icc (F_antideriv 0) (F_antideriv u) :=
    ⟨by simpa [F_antideriv_zero] using hx0, hu_gt.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hu continuous_F_antideriv.continuousOn hx_mem
  exact ⟨t, ht.1, hft⟩

noncomputable def T_real (x : ℝ) : ℝ :=
  if h : 0 ≤ x ∧ x < R_val then Classical.choose (exists_F_antideriv_eq h.1 h.2) else 0

lemma T_real_nonneg (x : ℝ) : 0 ≤ T_real x := by
  unfold T_real
  split_ifs with h
  · exact (Classical.choose_spec (exists_F_antideriv_eq h.1 h.2)).1
  · exact le_rfl

lemma F_antideriv_T_real {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    F_antideriv (T_real x) = x := by
  unfold T_real
  rw [dif_pos ⟨hx0, hxR⟩]
  exact (Classical.choose_spec (exists_F_antideriv_eq hx0 hxR)).2

lemma T_real_F_antideriv {t : ℝ} (ht : 0 ≤ t) :
    T_real (F_antideriv t) = t := by
  have hx0 : 0 ≤ F_antideriv t := F_antideriv_nonneg ht
  have hxR : F_antideriv t < R_val := F_antideriv_lt_R t
  exact strictMono_F_antideriv.injective (F_antideriv_T_real hx0 hxR)

lemma T_real_zero : T_real 0 = 0 := by
  simpa [F_antideriv_zero] using T_real_F_antideriv (t := 0) le_rfl

lemma strictMonoOn_T_real : StrictMonoOn T_real (Set.Ico 0 R_val) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hF : F_antideriv (T_real y) ≤ F_antideriv (T_real x) :=
    strictMono_F_antideriv.monotone hle
  rw [F_antideriv_T_real hy.1 hy.2, F_antideriv_T_real hx.1 hx.2] at hF
  linarith

lemma T_real_gt_one_of_gt_F_one {x : ℝ} (hx : F_antideriv 1 < x) (hxR : x < R_val) :
    1 < T_real x := by
  have hx0 : 0 ≤ x := (F_antideriv_nonneg (t := 1) (by norm_num)).trans hx.le
  rw [← F_antideriv_T_real hx0 hxR] at hx
  exact strictMono_F_antideriv.lt_iff_lt.1 hx

lemma tendsto_T_real_atTop : Tendsto T_real (𝓝[<] R_val) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let B : ℝ := max b 0
  have hFB : F_antideriv B < R_val := F_antideriv_lt_R B
  have hB0 : 0 ≤ F_antideriv B := F_antideriv_nonneg (le_max_right b 0)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds hFB] with x hx_gt hx_lt
  have hx_lt' : x < R_val := hx_lt
  have hx0 : 0 ≤ x := hB0.trans hx_gt.le
  have h1 : B ≤ T_real x := by
    rw [← F_antideriv_T_real hx0 hx_lt'] at hx_gt
    exact (strictMono_F_antideriv.le_iff_le).1 hx_gt.le
  exact (le_max_left b 0).trans h1

lemma continuousOn_T_real : ContinuousOn T_real (Set.Ico 0 R_val) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hx0 : 0 ≤ T_real x := T_real_nonneg x
  have hFx : F_antideriv (T_real x) = x := F_antideriv_T_real hx.1 hx.2
  have h_hi : x < F_antideriv (T_real x + ε / 2) := by
    calc
      x = F_antideriv (T_real x) := hFx.symm
      _ < F_antideriv (T_real x + ε / 2) := strictMono_F_antideriv (by linarith)
  by_cases htx : T_real x = 0
  · have hx_zero : x = 0 := by rw [← hFx, htx, F_antideriv_zero]
    have hF_pos : 0 < F_antideriv (ε / 2) := by
      rw [← F_antideriv_zero]
      exact strictMono_F_antideriv (by linarith)
    refine ⟨F_antideriv (ε / 2), hF_pos, fun y hy hxy => ?_⟩
    have hy0 : 0 ≤ T_real y := T_real_nonneg y
    have hFy_lt : F_antideriv (T_real y) < F_antideriv (ε / 2) := by
      rw [F_antideriv_T_real hy.1 hy.2]
      rw [Real.dist_eq, hx_zero, sub_zero, abs_of_nonneg hy.1] at hxy
      exact hxy
    have hty_lt : T_real y < ε / 2 := strictMono_F_antideriv.lt_iff_lt.1 hFy_lt
    rw [Real.dist_eq, htx, sub_zero, abs_of_nonneg hy0]
    linarith
  · have htx_pos : 0 < T_real x := lt_of_le_of_ne hx0 (Ne.symm htx)
    let lo : ℝ := max 0 (T_real x - ε / 2)
    have h_lo_lt : lo < T_real x := max_lt htx_pos (by linarith)
    have h_lo : F_antideriv lo < x := by
      calc
        F_antideriv lo < F_antideriv (T_real x) := strictMono_F_antideriv h_lo_lt
        _ = x := hFx
    let δ : ℝ := min (x - F_antideriv lo) (F_antideriv (T_real x + ε / 2) - x)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have h_lo_lt_y : F_antideriv lo < F_antideriv (T_real y) := by
      rw [F_antideriv_T_real hy.1 hy.2]
      have h1 : x - y ≤ |y - x| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith [lt_of_le_of_lt h1 hxy, min_le_left (x - F_antideriv lo) (F_antideriv (T_real x + ε / 2) - x)]
    have h_y_lt_hi : F_antideriv (T_real y) < F_antideriv (T_real x + ε / 2) := by
      rw [F_antideriv_T_real hy.1 hy.2]
      have h1 : y - x ≤ |y - x| := le_abs_self _
      linarith [lt_of_le_of_lt h1 hxy, min_le_right (x - F_antideriv lo) (F_antideriv (T_real x + ε / 2) - x)]
    have h1 : lo < T_real y := strictMono_F_antideriv.lt_iff_lt.1 h_lo_lt_y
    have h2 : T_real y < T_real x + ε / 2 := strictMono_F_antideriv.lt_iff_lt.1 h_y_lt_hi
    have hlo_ge : T_real x - ε / 2 ≤ lo := le_max_right _ _
    rw [abs_lt]
    constructor <;> linarith

lemma hasDerivAt_T_real {x : ℝ} (hx0 : 0 < x) (hxR : x < R_val) :
    HasDerivAt T_real (1 + T_real x ^ 4) x := by
  have hcont : ContinuousAt T_real x :=
    (continuousOn_T_real x ⟨hx0.le, hxR⟩).continuousAt (Ico_mem_nhds hx0 hxR)
  have hF : HasDerivAt F_antideriv (1 / (1 + T_real x ^ 4)) (T_real x) :=
    hasDerivAt_F_antideriv (T_real x)
  have hne : (1 / (1 + T_real x ^ 4) : ℝ) ≠ 0 := by positivity
  have hev : ∀ᶠ y in 𝓝 x, F_antideriv (T_real y) = y := by
    filter_upwards [Ico_mem_nhds hx0 hxR] with y hy
    exact F_antideriv_T_real hy.1 hy.2
  simpa using hF.of_local_left_inverse hcont hne hev

noncomputable def G_c (w : ℂ) : ℂ :=
  ∑' m : ℕ, (((-1 : ℂ) ^ m / (4 * (m : ℂ) + 3)) * w ^ (4 * m + 3))

noncomputable def G_r (w : ℝ) : ℝ :=
  ∑' m : ℕ, (((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * w ^ (4 * m + 3))

lemma summable_G_c {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ => ((-1 : ℂ) ^ m / (4 * (m : ℂ) + 3)) * w ^ (4 * m + 3)) := by
  have h4 : ‖w ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by decide)
  have hg : Summable (fun m : ℕ => ‖w ^ 4‖ ^ m) := summable_geometric_of_lt_one (norm_nonneg _) h4
  refine .of_norm_bounded (hg.mul_left (‖w‖ ^ 3)) fun m => ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
  have hden : (1 : ℝ) ≤ ‖(4 * (m : ℂ) + 3)‖ := by
    have heq : (4 * (m : ℂ) + 3) = ((4 * (m : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdiv : 1 / ‖4 * (m : ℂ) + 3‖ ≤ 1 := div_le_one_of_le₀ hden (by positivity)
  have hp : ‖w‖ ^ (4 * m + 3) = ‖w‖ ^ 3 * ‖w ^ 4‖ ^ m := by
    rw [norm_pow, pow_add, pow_mul]
    ring
  rw [hp]
  calc
    1 / ‖4 * (m : ℂ) + 3‖ * (‖w‖ ^ 3 * ‖w ^ 4‖ ^ m)
      ≤ 1 * (‖w‖ ^ 3 * ‖w ^ 4‖ ^ m) := by gcongr
    _ = ‖w‖ ^ 3 * ‖w ^ 4‖ ^ m := one_mul _

lemma summable_G_r {w : ℝ} (hw : |w| < 1) :
    Summable (fun m : ℕ => ((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * w ^ (4 * m + 3)) := by
  have hwc : ‖(w : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hw
  have hc := (summable_G_c hwc).norm
  refine .of_norm_bounded hc fun m => ?_
  have hcast : ((((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * w ^ (4 * m + 3) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ m / (4 * (m : ℂ) + 3)) * (w : ℂ) ^ (4 * m + 3)) := by
    push_cast; ring
  rw [← Complex.norm_real, hcast]

lemma hasDerivAt_G_r {w : ℝ} (hw : |w| < 1) :
    HasDerivAt G_r (w ^ 2 / (1 + w ^ 4)) w := by
  let r : ℝ := (|w| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith [abs_nonneg w]
  have hwr : w ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    dsimp [r]; linarith
  let u : ℕ → ℝ := fun m => r ^ (4 * m + 2)
  have hu : Summable u := by
    have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have hgeom := (summable_geometric_of_lt_one (by positivity) hr4).mul_left (r ^ 2)
    refine hgeom.congr fun m => ?_
    dsimp [u]
    rw [pow_add, pow_mul]
    ring
  have h_sum_deriv : HasDerivAt
      (fun z : ℝ => ∑' m : ℕ, ((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * z ^ (4 * m + 3))
      (∑' m : ℕ, (-1 : ℝ) ^ m * w ^ (4 * m + 2)) w := by
    refine hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball (0 : ℝ) r)
      (g := fun m z => ((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * z ^ (4 * m + 3))
      (g' := fun m z => (-1 : ℝ) ^ m * z ^ (4 * m + 2))
      hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
      (fun m y _ => ?_) (fun m y hy => ?_) (Metric.mem_ball_self hr0) ?_ hwr
    · have hd : HasDerivAt (fun z : ℝ => ((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * z ^ (4 * m + 3))
          (((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * (((4 * m + 3 : ℕ) : ℝ) * y ^ (4 * m + 2))) y :=
        (hasDerivAt_pow (4 * m + 3) y).const_mul _
      refine hd.congr_deriv ?_
      have hne : (4 * (m : ℝ) + 3) ≠ 0 := by positivity
      have hcast : ((4 * m + 3 : ℕ) : ℝ) = 4 * (m : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      field_simp [hne]
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg y) hy.le _
    · exact summable_G_r (by norm_num : |(0 : ℝ)| < 1)
  change HasDerivAt G_r (w ^ 2 / (1 + w ^ 4)) w
  have hG_eq : (fun z : ℝ => ∑' m : ℕ, ((-1 : ℝ) ^ m / (4 * (m : ℝ) + 3)) * z ^ (4 * m + 3)) = G_r := rfl
  rw [hG_eq] at h_sum_deriv
  refine h_sum_deriv.congr_deriv ?_
  have hw4 : ‖-(w ^ 4)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_pow]
    exact pow_lt_one₀ (abs_nonneg w) hw (by decide)
  have hgeom := (hasSum_geometric_of_norm_lt_one hw4).mul_left (w ^ 2)
  have h4 : (1 : ℝ) - -(w ^ 4) = 1 + w ^ 4 := by ring
  rw [div_eq_mul_inv, ← h4, ← hgeom.tsum_eq]
  refine tsum_congr fun m => ?_
  calc
    (-1 : ℝ) ^ m * w ^ (4 * m + 2) = w ^ 2 * ((-1 : ℝ) ^ m * (w ^ 4) ^ m) := by
      rw [← pow_mul]; ring
    _ = w ^ 2 * ((-1 : ℝ) * w ^ 4) ^ m := by rw [mul_pow]
    _ = w ^ 2 * (-w ^ 4) ^ m := by ring

lemma tendsto_G_r_zero : Tendsto G_r (𝓝 0) (𝓝 0) := by
  have h0 : G_r 0 = 0 := by unfold G_r; simp
  simpa [h0] using (hasDerivAt_G_r (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto

lemma R_sub_F_inv_eq_G_r {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    R_val - F_antideriv (1 / w) = G_r w := by
  let h (z : ℝ) : ℝ := R_val - F_antideriv (1 / z) - G_r z
  have h_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := hz.1.ne'
    have hinv : HasDerivAt (fun x : ℝ => 1 / x) (-(z ^ 2)⁻¹) z := by
      simpa [one_div] using hasDerivAt_inv hz0
    have hF : HasDerivAt (fun x : ℝ => R_val - F_antideriv (1 / x))
        (-(1 / (1 + (1 / z) ^ 4) * (-(z ^ 2)⁻¹))) z :=
      ((hasDerivAt_F_antideriv (1 / z)).comp z hinv).const_sub R_val
    have hG : HasDerivAt G_r (z ^ 2 / (1 + z ^ 4)) z :=
      hasDerivAt_G_r (by rw [abs_of_pos hz.1]; exact hz.2)
    have hcomb : HasDerivAt h (-(1 / (1 + (1 / z) ^ 4) * (-(z ^ 2)⁻¹)) - z ^ 2 / (1 + z ^ 4)) z :=
      hF.sub hG
    refine hcomb.congr_deriv ?_
    simp only [one_div, inv_pow]
    have h1 : 1 + z ^ 4 ≠ 0 := by positivity
    have h2 : 1 + (z ^ 4)⁻¹ ≠ 0 := by positivity
    field_simp [hz0, h1, h2]
    ring
  have h_tendsto : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => 1 / z) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hF_t : Tendsto (fun z : ℝ => R_val - F_antideriv (1 / z)) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun z : ℝ => R_val - F_antideriv (1 / z)) (𝓝[>] 0) (𝓝 (R_val - R_val)) :=
        tendsto_const_nhds.sub (tendsto_F_antideriv_atTop.comp h1)
      simpa [sub_self] using ht
    have hG_t : Tendsto G_r (𝓝[>] 0) (𝓝 0) := tendsto_G_r_zero.mono_left nhdsWithin_le_nhds
    exact hF_t.sub hG_t |>.trans (by simp)
  have h_const : ∀ z ∈ Set.Ioo (0 : ℝ) 1, h z = h w := by
    intro z hz
    let lo := min z w
    let hi := max z w
    have hlo0 : 0 < lo := lt_min hz.1 hw0
    have hhi1 : hi < 1 := max_lt hz.2 hw1
    have hle : lo ≤ hi := le_trans (min_le_left _ _) (le_max_left _ _)
    have h_diff : ∀ x ∈ Set.Icc lo hi, HasDerivAt h 0 x :=
      fun x hx => h_deriv x ⟨lt_of_lt_of_le hlo0 hx.1, lt_of_le_of_lt hx.2 hhi1⟩
    have h_cont : ContinuousOn h (Set.Icc lo hi) :=
      fun x hx => (h_diff x hx).continuousAt.continuousWithinAt
    have h_mono : MonotoneOn h (Set.Icc lo hi) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc lo hi) h_cont
        (fun x hx => (h_diff x (interior_subset hx)).hasDerivWithinAt) (fun _ _ => le_rfl)
    have h_anti : AntitoneOn h (Set.Icc lo hi) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc lo hi) h_cont
        (fun x hx => (h_diff x (interior_subset hx)).hasDerivWithinAt) (fun _ _ => le_rfl)
    have hz_mem : z ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
    have hw_mem : w ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
    have h1 : h lo ≤ h z := h_mono ⟨le_rfl, hle⟩ hz_mem (min_le_left _ _)
    have h2 : h z ≤ h lo := h_anti ⟨le_rfl, hle⟩ hz_mem (min_le_left _ _)
    have h3 : h lo ≤ h w := h_mono ⟨le_rfl, hle⟩ hw_mem (min_le_right _ _)
    have h4 : h w ≤ h lo := h_anti ⟨le_rfl, hle⟩ hw_mem (min_le_right _ _)
    linarith
  have hw_eq_zero : h w = 0 := by
    refine tendsto_nhds_unique (f := h) (l := 𝓝[>] 0) (b := 0) ?_ h_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with z hz
    exact (h_const z hz).symm
  dsimp [h] at hw_eq_zero
  linarith

end SectionA

section SectionB

lemma coeff_mul_nonneg_of_le {P Q : PowerSeries ℝ} {n : ℕ}
    (hP : ∀ i ≤ n, 0 ≤ PowerSeries.coeff i P) (hQ : ∀ j ≤ n, 0 ≤ PowerSeries.coeff j Q) :
    0 ≤ PowerSeries.coeff n (P * Q) := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_nonneg fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  exact mul_nonneg (hP p.1 (by omega)) (hQ p.2 (by omega))

lemma coeff_mul_eq_zero_of_mod4 {P Q : PowerSeries ℝ} {n k1 k2 : ℕ}
    (hP : ∀ i ≤ n, i % 4 ≠ k1 % 4 → PowerSeries.coeff i P = 0)
    (hQ : ∀ j ≤ n, j % 4 ≠ k2 % 4 → PowerSeries.coeff j Q = 0)
    (hn : n % 4 ≠ (k1 + k2) % 4) :
    PowerSeries.coeff n (P * Q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  by_cases hp1 : p.1 % 4 = k1 % 4
  · have hp2 : p.2 % 4 ≠ k2 % 4 := by omega
    rw [hQ p.2 (by omega) hp2, mul_zero]
  · rw [hP p.1 (by omega) hp1, zero_mul]

lemma T_coeffs_props {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4) :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n T ∧ (n % 4 ≠ 1 → PowerSeries.coeff n T = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · have hc0 : PowerSeries.coeff 0 T = 0 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hT0
      exact ⟨by linarith [hc0], fun _ => hc0⟩
    · have h_rec : PowerSeries.coeff (m + 1) T * ((m : ℝ) + 1) =
          PowerSeries.coeff m (1 + T ^ 4) := by
        rw [← PowerSeries.coeff_derivative T m, hTd]
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hT_nonneg : ∀ i ≤ m, 0 ≤ PowerSeries.coeff i T := fun i hi => (ih i (by omega)).1
      have hT_mod : ∀ i ≤ m, i % 4 ≠ 1 % 4 → PowerSeries.coeff i T = 0 :=
        fun i hi hmod => (ih i (by omega)).2 (by simpa using hmod)
      have hT2_nonneg : ∀ i ≤ m, 0 ≤ PowerSeries.coeff i (T ^ 2) := fun i hi => by
        rw [sq]
        exact coeff_mul_nonneg_of_le (fun a ha => hT_nonneg a (by omega))
          (fun b hb => hT_nonneg b (by omega))
      have hT2_mod : ∀ i ≤ m, i % 4 ≠ (1 + 1) % 4 → PowerSeries.coeff i (T ^ 2) = 0 :=
        fun i hi hmod => by
        rw [sq]
        exact coeff_mul_eq_zero_of_mod4 (fun a ha => hT_mod a (by omega))
          (fun b hb => hT_mod b (by omega)) hmod
      have hT4_nonneg : 0 ≤ PowerSeries.coeff m (T ^ 4) := by
        rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
        exact coeff_mul_nonneg_of_le hT2_nonneg hT2_nonneg
      have hT4_mod : m % 4 ≠ 0 → PowerSeries.coeff m (T ^ 4) = 0 := fun hmod => by
        rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
        exact coeff_mul_eq_zero_of_mod4 hT2_mod hT2_mod (by omega)
      have h1_nonneg : 0 ≤ PowerSeries.coeff m (1 : PowerSeries ℝ) := by
        by_cases hm0 : m = 0 <;> simp [PowerSeries.coeff_one, hm0]
      have h1_mod : m % 4 ≠ 0 → PowerSeries.coeff m (1 : PowerSeries ℝ) = 0 := fun hmod => by
        by_cases hm0 : m = 0
        · subst hm0; contradiction
        · simp [PowerSeries.coeff_one, hm0]
      rw [map_add] at h_rec
      constructor
      · have hsum_nonneg : 0 ≤ PowerSeries.coeff m (1 : PowerSeries ℝ) + PowerSeries.coeff m (T ^ 4) :=
          add_nonneg h1_nonneg hT4_nonneg
        nlinarith [h_rec, hsum_nonneg]
      · intro hmod
        have hm0 : m % 4 ≠ 0 := by omega
        rw [h1_mod hm0, hT4_mod hm0, add_zero] at h_rec
        nlinarith [h_rec, hm_pos]

lemma T_pow3_coeffs_props {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4) :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (T ^ 3) ∧ (n % 4 ≠ 3 → PowerSeries.coeff n (T ^ 3) = 0) := by
  have hT := T_coeffs_props hT0 hTd
  intro n
  have hT2_nonneg : ∀ i ≤ n, 0 ≤ PowerSeries.coeff i (T ^ 2) := fun i _ => by
    rw [sq]; exact coeff_mul_nonneg_of_le (fun a _ => (hT a).1) (fun b _ => (hT b).1)
  have hT2_mod : ∀ i ≤ n, i % 4 ≠ 2 % 4 → PowerSeries.coeff i (T ^ 2) = 0 := fun i _ hmod => by
    rw [sq]; exact coeff_mul_eq_zero_of_mod4 (k1 := 1) (k2 := 1)
      (fun a _ ha => (hT a).2 ha) (fun b _ hb => (hT b).2 hb) hmod
  rw [show T ^ 3 = T * T ^ 2 by ring]
  refine ⟨coeff_mul_nonneg_of_le (fun a _ => (hT a).1) (fun b hb => hT2_nonneg b hb), fun hmod => ?_⟩
  exact coeff_mul_eq_zero_of_mod4 (k1 := 1) (k2 := 2)
    (fun a _ ha => (hT a).2 ha) (fun b hb hb' => hT2_mod b hb hb') hmod

lemma C_coeffs_mod {C T : PowerSeries ℝ}
    (_hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C) :
    ∀ n : ℕ, n % 4 ≠ 0 → PowerSeries.coeff n C = 0 := by
  have hT3 := T_pow3_coeffs_props hT0 hTd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hmod
    rcases n with _ | m
    · simp at hmod
    · have h_rec : PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1) =
          -PowerSeries.coeff m (T ^ 3 * C) := by
        rw [← PowerSeries.coeff_derivative C m, hCd, neg_mul, map_neg]
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hzero : PowerSeries.coeff m (T ^ 3 * C) = 0 := by
        refine coeff_mul_eq_zero_of_mod4 (k1 := 3) (k2 := 0) ?_ ?_ (by omega)
        · intro a _ ha; exact (hT3 a).2 (by simpa using ha)
        · intro b hb hb'; exact ih b (by omega) (by simpa using hb')
      rw [hzero, neg_zero] at h_rec
      nlinarith [h_rec, hm_pos]

noncomputable def partialSum (N : ℕ) (P : PowerSeries ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, PowerSeries.coeff n P * x ^ n

lemma partialSum_nonneg {N : ℕ} {P : PowerSeries ℝ} {x : ℝ}
    (hP : ∀ n < N, 0 ≤ PowerSeries.coeff n P) (hx : 0 ≤ x) :
    0 ≤ partialSum N P x :=
  Finset.sum_nonneg fun n hn => mul_nonneg (hP n (Finset.mem_range.1 hn)) (pow_nonneg hx n)

lemma hasDerivAt_partialSum (N : ℕ) (P : PowerSeries ℝ) (x : ℝ) :
    HasDerivAt (partialSum (N + 1) P) (partialSum N (PowerSeries.derivative ℝ P) x) x := by
  unfold partialSum
  have hsum : HasDerivAt (fun z : ℝ => ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n P * z ^ n)
      (∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n P * ((n : ℝ) * x ^ (n - 1))) x := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simpa [mul_assoc] using ((hasDerivAt_pow n x).const_mul (PowerSeries.coeff n P))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_derivative]
  push_cast
  ring

lemma partialSum_mul_le {N : ℕ} {P Q : PowerSeries ℝ} {x : ℝ}
    (hP : ∀ i < N, 0 ≤ PowerSeries.coeff i P)
    (hQ : ∀ j < N, 0 ≤ PowerSeries.coeff j Q)
    (hx : 0 ≤ x) :
    partialSum N (P * Q) x ≤ partialSum N P x * partialSum N Q x := by
  unfold partialSum
  conv_lhs => simp only [PowerSeries.coeff_mul, Finset.sum_mul]
  let g : ℕ × ℕ → ℝ := fun p => (PowerSeries.coeff p.1 P * x ^ p.1) * (PowerSeries.coeff p.2 Q * x ^ p.2)
  have hg_nonneg : ∀ p ∈ Finset.range N ×ˢ Finset.range N, 0 ≤ g p := fun p hp => by
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    exact mul_nonneg (mul_nonneg (hP p.1 (Finset.mem_range.1 hp1)) (pow_nonneg hx _))
      (mul_nonneg (hQ p.2 (Finset.mem_range.1 hp2)) (pow_nonneg hx _))
  have hLHS : (∑ n ∈ Finset.range N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q * x ^ n) =
      ∑ p ∈ (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal, g p := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p hp => ?_
      have hn : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      dsimp [g]
      rw [← hn, pow_add]
      ring
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have ha : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hpa
      have hb : p.1 + p.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hpb
      exact hab (ha.symm.trans hb)
  have hsub : (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal ⊆
      Finset.range N ×ˢ Finset.range N := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨n, hn, hp_ant⟩
    have hn' : n < N := Finset.mem_range.1 hn
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp_ant
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  have hRHS : (∑ i ∈ Finset.range N, PowerSeries.coeff i P * x ^ i) *
      (∑ j ∈ Finset.range N, PowerSeries.coeff j Q * x ^ j) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, g p := by
    rw [Finset.sum_mul_sum, Finset.sum_product]
  rw [hLHS, hRHS]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hg_nonneg p hp

lemma partialSum_mono {M N : ℕ} {P : PowerSeries ℝ} {x : ℝ}
    (hMN : M ≤ N) (hP : ∀ n < N, 0 ≤ PowerSeries.coeff n P) (hx : 0 ≤ x) :
    partialSum M P x ≤ partialSum N P x := by
  unfold partialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun n hn _ =>
    mul_nonneg (hP n (Finset.mem_range.1 hn)) (pow_nonneg hx n)

lemma partialSum_T_le_T_real {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    partialSum (N + 1) T x ≤ T_real x := by
  have hT := T_coeffs_props hT0 hTd
  have hT2_nonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (T ^ 2) := fun n => by
    rw [sq]; exact coeff_mul_nonneg_of_le (fun a _ => (hT a).1) (fun b _ => (hT b).1)
  let g (z : ℝ) : ℝ := F_antideriv (partialSum (N + 1) T z) - z
  have hg0 : g 0 = 0 := by
    have hp0 : partialSum (N + 1) T 0 = 0 := by
      unfold partialSum
      rw [Finset.sum_range_succ']
      have hc0 : PowerSeries.coeff 0 T = 0 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hT0
      simp [hc0]
    simp [g, hp0, F_antideriv_zero]
  have hg_deriv : ∀ z : ℝ, 0 ≤ z →
      HasDerivAt g (partialSum N (PowerSeries.derivative ℝ T) z /
        (1 + partialSum (N + 1) T z ^ 4) - 1) z := by
    intro z _
    exact (((hasDerivAt_F_antideriv (partialSum (N + 1) T z)).comp z
      (hasDerivAt_partialSum N T z)).sub (hasDerivAt_id z)).congr_deriv (by ring)
  have hg_nonpos : ∀ z : ℝ, 0 ≤ z →
      partialSum N (PowerSeries.derivative ℝ T) z / (1 + partialSum (N + 1) T z ^ 4) - 1 ≤ 0 := by
    intro z hz
    have h_bound : partialSum N (PowerSeries.derivative ℝ T) z ≤ 1 + partialSum (N + 1) T z ^ 4 := by
      rw [hTd]
      have h1 : partialSum N (1 + T ^ 4) z = partialSum N (1 : PowerSeries ℝ) z + partialSum N (T ^ 4) z := by
        unfold partialSum
        simp [map_add, add_mul, Finset.sum_add_distrib]
      rw [h1]
      have h_one : partialSum N (1 : PowerSeries ℝ) z ≤ 1 := by
        rcases N with _ | M
        · simp [partialSum]
        · unfold partialSum
          rw [Finset.sum_range_succ']
          have hrest : ∑ n ∈ Finset.range M, PowerSeries.coeff (n + 1) (1 : PowerSeries ℝ) * z ^ (n + 1) = 0 := by
            refine Finset.sum_eq_zero fun n _ => ?_
            simp [PowerSeries.coeff_one]
          rw [hrest]
          simp
      have hT4 : partialSum N (T ^ 4) z ≤ partialSum (N + 1) T z ^ 4 := by
        rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
        calc
          partialSum N (T ^ 2 * T ^ 2) z ≤ partialSum N (T ^ 2) z * partialSum N (T ^ 2) z :=
            partialSum_mul_le (fun a _ => hT2_nonneg a) (fun b _ => hT2_nonneg b) hz
          _ = partialSum N (T ^ 2) z ^ 2 := (sq _).symm
          _ ≤ (partialSum N T z * partialSum N T z) ^ 2 := by
            gcongr
            · exact partialSum_nonneg (fun a _ => hT2_nonneg a) hz
            · rw [sq]; exact partialSum_mul_le (fun a _ => (hT a).1) (fun b _ => (hT b).1) hz
          _ = partialSum N T z ^ 4 := by ring
          _ ≤ partialSum (N + 1) T z ^ 4 := by
            gcongr
            · exact partialSum_nonneg (fun a _ => (hT a).1) hz
            · exact partialSum_mono (Nat.le_succ N) (fun a _ => (hT a).1) hz
      linarith
    have hden : 0 < 1 + partialSum (N + 1) T z ^ 4 := by positivity
    rw [sub_nonpos, div_le_one hden]
    exact h_bound
  have hgx_le : g x ≤ g 0 := by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · exact le_rfl
    · have hg_all : ∀ z : ℝ, HasDerivAt g
          (partialSum N (PowerSeries.derivative ℝ T) z / (1 + partialSum (N + 1) T z ^ 4) - 1) z :=
        fun z => (((hasDerivAt_F_antideriv (partialSum (N + 1) T z)).comp z
          (hasDerivAt_partialSum N T z)).sub (hasDerivAt_id z)).congr_deriv (by ring)
      have hcont : ContinuousOn g (Set.Icc 0 x) :=
        fun z _ => (hg_all z).continuousAt.continuousWithinAt
      have hanti : AntitoneOn g (Set.Icc 0 x) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hcont
          (fun z hz => (hg_all z).hasDerivWithinAt)
          (fun z hz => hg_nonpos z (interior_subset hz).1)
      exact hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have hFx : F_antideriv (partialSum (N + 1) T x) ≤ F_antideriv (T_real x) := by
    rw [F_antideriv_T_real hx0 hxR]
    dsimp [g] at hgx_le hg0
    linarith
  exact strictMono_F_antideriv.le_iff_le.1 hFx

lemma summable_T_series {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    Summable (fun n : ℕ => PowerSeries.coeff n T * x ^ n) := by
  have hT := T_coeffs_props hT0 hTd
  refine summable_of_sum_range_le (c := T_real x)
    (fun n => mul_nonneg (hT n).1 (pow_nonneg hx0 n)) fun N => ?_
  rcases N with _ | M
  · simpa using T_real_nonneg x
  · exact partialSum_T_le_T_real hT0 hTd M hx0 hxR

lemma summable_norm_T_series {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    {x : ℝ} (hxR : |x| < R_val) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n T * x ^ n‖) := by
  have hT := T_coeffs_props hT0 hTd
  refine (summable_T_series hT0 hTd (abs_nonneg x) hxR).congr fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hT n).1]

lemma tsum_mul_ps {P Q : PowerSeries ℝ} {x : ℝ}
    (hP : Summable fun n : ℕ => ‖PowerSeries.coeff n P * x ^ n‖)
    (hQ : Summable fun n : ℕ => ‖PowerSeries.coeff n Q * x ^ n‖) :
    ((∑' n : ℕ, PowerSeries.coeff n P * x ^ n) * (∑' n : ℕ, PowerSeries.coeff n Q * x ^ n) =
      ∑' n : ℕ, PowerSeries.coeff n (P * Q) * x ^ n) ∧
      Summable (fun n : ℕ => ‖PowerSeries.coeff n (P * Q) * x ^ n‖) := by
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hP hQ
  have heq : (fun n : ℕ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff kl.1 P * x ^ kl.1) * (PowerSeries.coeff kl.2 Q * x ^ kl.2)) =
      fun n : ℕ => PowerSeries.coeff n (P * Q) * x ^ n := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hn : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hkl
    rw [← hn, pow_add]
    ring
  have hnorm_sum : Summable (fun n : ℕ => ‖PowerSeries.coeff n (P * Q) * x ^ n‖) := by
    refine hsum.congr fun n => ?_
    have h1 := congrFun heq n
    change ‖∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff kl.1 P * x ^ kl.1 * (PowerSeries.coeff kl.2 Q * x ^ kl.2)‖ =
      ‖PowerSeries.coeff n (P * Q) * x ^ n‖
    rw [h1]
  refine ⟨?_, hnorm_sum⟩
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hQ, heq]

lemma T_sum_eq_T_real {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    (∑' n : ℕ, PowerSeries.coeff n T * x ^ n) = T_real x := by
  have hT := T_coeffs_props hT0 hTd
  let Ts (z : ℝ) : ℝ := ∑' n : ℕ, PowerSeries.coeff n T * z ^ n
  have h_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) R_val, HasDerivAt Ts (1 + Ts z ^ 4) z := by
    intro z hz
    let r : ℝ := (z + R_val) / 2
    have hzr : z < r := by dsimp [r]; linarith [hz.2]
    have hrR : r < R_val := by dsimp [r]; linarith [hz.2]
    have hr0 : 0 < r := lt_trans hz.1 hzr
    have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hzr
    have h_deriv_sum : HasDerivAt Ts
        (∑' n : ℕ, PowerSeries.coeff (n + 1) T * ((n : ℝ) + 1) * z ^ n) z := by
      let u : ℕ → ℝ := fun n =>
        |PowerSeries.coeff n T| * ((n : ℝ) * r ^ (n - 1))
      have hu : Summable u := by
        have hT4_r : Summable (fun n : ℕ => ‖PowerSeries.coeff n (T ^ 4) * r ^ n‖) := by
          have := summable_norm_T_series hT0 hTd (by rw [abs_of_pos hr0]; exact hrR)
          have h2 := (tsum_mul_ps this this).2
          have h4 := (tsum_mul_ps h2 h2).2
          simpa [show T ^ 4 = (T * T) * (T * T) by ring] using h4
        have h_one : Summable (fun n : ℕ => ‖PowerSeries.coeff n (1 : PowerSeries ℝ) * r ^ n‖) := by
          refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
          simp only [Finset.mem_singleton] at hn
          simp [PowerSeries.coeff_one, hn]
        have h_add : Summable (fun n : ℕ => ‖PowerSeries.coeff n (1 + T ^ 4) * r ^ n‖) := by
          refine (h_one.add hT4_r).of_norm_bounded fun n => ?_
          rw [norm_norm, map_add, add_mul]
          exact norm_add_le _ _
        have h_shift : Summable (fun n : ℕ =>
            if n = 0 then (0 : ℝ) else ‖PowerSeries.coeff (n - 1) (1 + T ^ 4) * r ^ (n - 1)‖) := by
          rw [← summable_nat_add_iff 1]
          simpa using h_add
        refine h_shift.congr fun n => ?_
        rcases n with _ | m
        · simp [u]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrec : PowerSeries.coeff (m + 1) T * ((m : ℝ) + 1) =
              PowerSeries.coeff m (1 + T ^ 4) := by
            rw [← PowerSeries.coeff_derivative T m, hTd]
          have hm1 : 0 ≤ PowerSeries.coeff (m + 1) T := (hT (m + 1)).1
          dsimp [u]
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          simp only [abs_mul, abs_pow, abs_of_nonneg hr0.le, abs_of_nonneg hm1]
          rw [hcast, ← mul_assoc, hrec, abs_of_nonneg]
          by_cases hm0 : m = 0
          · subst hm0; simp [show (T ^ 4) = (T * T) * (T * T) by ring]; positivity
          · rw [map_add, show PowerSeries.coeff m (1 : PowerSeries ℝ) = 0 by simp [PowerSeries.coeff_one, hm0], zero_add,
              show T ^ 4 = (T * T) * (T * T) by ring]
            exact coeff_mul_nonneg_of_le
              (fun a _ => coeff_mul_nonneg_of_le (fun c _ => (hT c).1) (fun d _ => (hT d).1))
              (fun b _ => coeff_mul_nonneg_of_le (fun c _ => (hT c).1) (fun d _ => (hT d).1))
      have h_ts := hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball (0 : ℝ) r)
        (g := fun n y => PowerSeries.coeff n T * y ^ n)
        (g' := fun n y => PowerSeries.coeff n T * ((n : ℝ) * y ^ (n - 1)))
        hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
        (fun n y _ => (hasDerivAt_pow n y).const_mul _)
        (fun n y hy => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
          dsimp [u]
          simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_pow]
          gcongr)
        (Metric.mem_ball_self hr0)
        (by simpa using summable_T_series hT0 hTd le_rfl R_pos) hz_ball
      change HasDerivAt Ts (∑' n : ℕ, PowerSeries.coeff n T * ((n : ℝ) * z ^ (n - 1))) z at h_ts
      refine h_ts.congr_deriv ?_
      have h_z_sum : Summable (fun n : ℕ => PowerSeries.coeff n T * ((n : ℝ) * z ^ (n - 1))) :=
        hu.of_norm_bounded fun n => by
          dsimp [u]
          simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_pow]
          gcongr
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz_ball
          exact hz_ball.le
      rw [h_z_sum.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      refine tsum_congr fun n => ?_
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      ring
    refine h_deriv_sum.congr_deriv ?_
    have hz_norm := summable_norm_T_series hT0 hTd (by rw [abs_of_pos hz.1]; exact hz.2)
    have hT2z := tsum_mul_ps hz_norm hz_norm
    have hT4z := tsum_mul_ps hT2z.2 hT2z.2
    have hT4_eq : ∑' n : ℕ, PowerSeries.coeff n (T ^ 4) * z ^ n = Ts z ^ 4 := by
      rw [show T ^ 4 = (T * T) * (T * T) by ring, ← hT4z.1, ← hT2z.1]
      dsimp [Ts]; ring
    have h1_sum : HasSum (fun n : ℕ => PowerSeries.coeff n (1 : PowerSeries ℝ) * z ^ n) 1 := by
      have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
      refine h0.congr_fun fun n => ?_
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    have h_shift_eq : (fun n : ℕ => PowerSeries.coeff (n + 1) T * ((n : ℝ) + 1) * z ^ n) =
        fun n : ℕ => PowerSeries.coeff n (1 : PowerSeries ℝ) * z ^ n + PowerSeries.coeff n (T ^ 4) * z ^ n := by
      ext n
      have hrec : PowerSeries.coeff (n + 1) T * ((n : ℝ) + 1) = PowerSeries.coeff n (1 + T ^ 4) := by
        rw [← PowerSeries.coeff_derivative T n, hTd]
      rw [map_add] at hrec
      rw [hrec]
      ring
    have hT4_sum : Summable (fun n : ℕ => PowerSeries.coeff n (T ^ 4) * z ^ n) := by
      rw [show T ^ 4 = (T * T) * (T * T) by ring]
      exact hT4z.2.of_norm
    rw [h_shift_eq, Summable.tsum_add h1_sum.summable hT4_sum, h1_sum.tsum_eq, hT4_eq]
  have hTs0 : Ts 0 = 0 := by
    have hc0 : PowerSeries.coeff 0 T = 0 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hT0
    dsimp [Ts]
    rw [tsum_eq_single 0]
    · simp [hc0]
    · intro n hn; simp [hn]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact hTs0.trans T_real_zero.symm
  · let q (z : ℝ) : ℝ := F_antideriv (Ts z) - z
    have hq0 : q 0 = 0 := by simp [q, hTs0, F_antideriv_zero]
    have hq_cont : ContinuousOn q (Set.Icc 0 x) := by
      have hTs_cont : ContinuousOn Ts (Set.Icc 0 x) := by
        let r : ℝ := (x + R_val) / 2
        have hxr : x < r := by dsimp [r]; linarith
        have hrR : r < R_val := by dsimp [r]; linarith
        have hr0 : 0 < r := lt_trans hx_pos hxr
        have hu := summable_T_series hT0 hTd hr0.le hrR
        have h_unif := tendstoUniformlyOn_tsum
          (f := fun n z => PowerSeries.coeff n T * z ^ n) (s := Set.Icc 0 x) hu fun n z hz => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hT n).1, abs_of_nonneg hz.1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 (hz.2.trans hxr.le) n) (hT n).1
        exact h_unif.continuousOn (Eventually.of_forall fun s =>
          (continuous_finsetSum s fun n _ =>
            continuous_const.mul (continuous_pow n)).continuousOn).frequently
      exact (continuous_F_antideriv.comp_continuousOn hTs_cont).sub continuousOn_id
    have hq_deriv : ∀ z ∈ Set.Ioo 0 x, HasDerivWithinAt q 0 (Set.Ioo 0 x) z := by
      intro z hz
      have hzR : z ∈ Set.Ioo 0 R_val := ⟨hz.1, hz.2.trans hxR⟩
      have hd := ((hasDerivAt_F_antideriv (Ts z)).comp z (h_deriv z hzR)).sub (hasDerivAt_id z)
      have hne : 1 + Ts z ^ 4 ≠ 0 := by positivity
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      field_simp [hne]
      ring
    have h_mono : MonotoneOn q (Set.Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hq_cont
        (fun z hz => by
          rw [interior_Icc] at hz ⊢
          exact hq_deriv z hz)
        (fun _ _ => le_rfl)
    have h_anti : AntitoneOn q (Set.Icc 0 x) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hq_cont
        (fun z hz => by
          rw [interior_Icc] at hz ⊢
          exact hq_deriv z hz)
        (fun _ _ => le_rfl)
    have hqx : q x = 0 := by
      have h1 := h_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      have h2 := h_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      linarith
    have hFx : F_antideriv (Ts x) = F_antideriv (T_real x) := by
      rw [F_antideriv_T_real hx0 hxR]
      dsimp [q] at hqx
      linarith
    exact strictMono_F_antideriv.injective hFx

noncomputable def b_seq (T : PowerSeries ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (∑ k : Finset.range (n + 1),
      PowerSeries.coeff (n - k.1) (T ^ 3) * b_seq T k.1) / ((n + 1 : ℕ) : ℝ)
decreasing_by exact Finset.mem_range.1 k.2

lemma b_seq_nonneg (T : PowerSeries ℝ)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4) :
    ∀ n : ℕ, 0 ≤ b_seq T n := by
  have hT3 := T_pow3_coeffs_props hT0 hTd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · simp [b_seq]
    · simp only [b_seq]
      refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (by positivity)
      exact mul_nonneg (hT3 _).1 (ih k.1 (Finset.mem_range.1 k.2))

lemma abs_coeff_C_le_b_seq {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C) :
    ∀ n : ℕ, |PowerSeries.coeff n C| ≤ b_seq T n := by
  have hT3 := T_pow3_coeffs_props hT0 hTd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · have hc0 : PowerSeries.coeff 0 C = 1 := by
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hC0
      simp [hc0, b_seq]
    · have hrec : PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1) =
          -PowerSeries.coeff m (T ^ 3 * C) := by
        rw [← PowerSeries.coeff_derivative C m, hCd, neg_mul, map_neg]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h_eq : PowerSeries.coeff (m + 1) C =
          -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              PowerSeries.coeff p.1 (T ^ 3) * PowerSeries.coeff p.2 C) / ((m : ℝ) + 1) := by
        rw [PowerSeries.coeff_mul] at hrec
        field_simp [hm_pos.ne']
        linarith
      rw [h_eq, abs_div, abs_neg, abs_of_pos hm_pos]
      have hcast_m : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      simp only [b_seq, hcast_m]
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      calc
        |∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff p.1 (T ^ 3) * PowerSeries.coeff p.2 C|
          ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              |PowerSeries.coeff p.1 (T ^ 3) * PowerSeries.coeff p.2 C| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              PowerSeries.coeff p.1 (T ^ 3) * |PowerSeries.coeff p.2 C| := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_of_nonneg (hT3 p.1).1]
        _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 (T ^ 3) * b_seq T p.2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : p.2 ≤ m := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega
            exact mul_le_mul_of_nonneg_left (ih p.2 (by omega)) (hT3 p.1).1
        _ = ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff (m - k) (T ^ 3) * b_seq T k := by
            rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
            rfl
        _ = ∑ k : Finset.range (m + 1), PowerSeries.coeff (m - k.1) (T ^ 3) * b_seq T k.1 := by
            exact (Finset.sum_coe_sort (Finset.range (m + 1))
              (fun k => PowerSeries.coeff (m - k) (T ^ 3) * b_seq T k)).symm

noncomputable def B_ps (T : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (b_seq T)

lemma B_ps_constantCoeff (T : PowerSeries ℝ) : PowerSeries.constantCoeff (B_ps T) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [B_ps, b_seq]

lemma B_ps_derivative (T : PowerSeries ℝ) :
    PowerSeries.derivative ℝ (B_ps T) = T ^ 3 * B_ps T := by
  ext m
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [B_ps, PowerSeries.coeff_mk, b_seq]
  rw [Finset.sum_coe_sort (Finset.range (m + 1))
    (fun k => PowerSeries.coeff (m - k) (T ^ 3) * b_seq T k)]
  rw [Finset.Nat.antidiagonal_eq_map', Finset.sum_map]
  have hsum : (∑ k ∈ Finset.range (m + 1),
      PowerSeries.coeff ((⟨fun i => (m - i, i), fun _ _ h => (Prod.ext_iff.1 h).2⟩ :
        ℕ ↪ ℕ × ℕ) k).1 (T ^ 3) *
      b_seq T ((⟨fun i => (m - i, i), fun _ _ h => (Prod.ext_iff.1 h).2⟩ :
        ℕ ↪ ℕ × ℕ) k).2) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff (m - k) (T ^ 3) * b_seq T k := rfl
  rw [hsum]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  field_simp [hm]

lemma partialSum_B_le {T : PowerSeries ℝ}
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    partialSum (N + 1) (B_ps T) x ≤ (1 + T_real x ^ 4) ^ ((1 : ℝ) / 4) := by
  have hT := T_coeffs_props hT0 hTd
  have hT3 := T_pow3_coeffs_props hT0 hTd
  have hb_nonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (B_ps T) := fun n => by
    simp [B_ps, b_seq_nonneg T hT0 hTd n]
  let h (z : ℝ) : ℝ := partialSum (N + 1) (B_ps T) z * (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4)
  have hh0 : h 0 = 1 := by
    have hp0 : partialSum (N + 1) (B_ps T) 0 = 1 := by
      unfold partialSum
      rw [Finset.sum_range_succ']
      simp [B_ps, b_seq]
    simp [h, hp0, T_real_zero]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simpa [h, T_real_zero] using hh0.le
  · have h_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) R_val,
        HasDerivAt h ((partialSum N (T ^ 3 * B_ps T) z - T_real z ^ 3 * partialSum (N + 1) (B_ps T) z) *
          (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4)) z := by
      intro z hz
      have hTz := hasDerivAt_T_real hz.1 hz.2
      have h1T4_pos : 0 < 1 + T_real z ^ 4 := by positivity
      have h_in : HasDerivAt (fun y : ℝ => 1 + T_real y ^ 4)
          (4 * T_real z ^ 3 * (1 + T_real z ^ 4)) z := by
        have hp4 : HasDerivAt (fun y : ℝ => T_real y ^ 4) (4 * T_real z ^ 3 * (1 + T_real z ^ 4)) z := by
          refine ((hasDerivAt_pow 4 (T_real z)).comp z hTz).congr_deriv ?_
          norm_num
        simpa using hp4.const_add 1
      have h_rpow : HasDerivAt (fun y : ℝ => (1 + T_real y ^ 4) ^ (-(1 : ℝ) / 4))
          ((-(1 : ℝ) / 4) * (1 + T_real z ^ 4) ^ ((-(1 : ℝ) / 4) - 1) *
            (4 * T_real z ^ 3 * (1 + T_real z ^ 4))) z :=
        show HasDerivAt ((fun t : ℝ => t ^ (-(1 : ℝ) / 4)) ∘ fun y : ℝ => 1 + T_real y ^ 4) _ z from
          (Real.hasDerivAt_rpow_const (x := 1 + T_real z ^ 4) (p := -(1 : ℝ) / 4)
            (Or.inl h1T4_pos.ne')).comp z h_in
      have h_rpow' : HasDerivAt (fun y : ℝ => (1 + T_real y ^ 4) ^ (-(1 : ℝ) / 4))
          (-T_real z ^ 3 * (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4)) z := by
        refine h_rpow.congr_deriv ?_
        have hmul : (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4 - 1) * (1 + T_real z ^ 4) =
            (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4) := by
          calc
            (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4 - 1) * (1 + T_real z ^ 4)
              = (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4 - 1) * (1 + T_real z ^ 4) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = (1 + T_real z ^ 4) ^ ((-(1 : ℝ) / 4 - 1) + 1) :=
                (Real.rpow_add h1T4_pos _ _).symm
            _ = (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4) := by ring_nf
        calc
          (-(1 : ℝ) / 4) * (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4 - 1) *
              (4 * T_real z ^ 3 * (1 + T_real z ^ 4))
            = -T_real z ^ 3 * ((1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4 - 1) * (1 + T_real z ^ 4)) := by ring
          _ = -T_real z ^ 3 * (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4) := by rw [hmul]
      have hB_deriv : HasDerivAt (partialSum (N + 1) (B_ps T)) (partialSum N (T ^ 3 * B_ps T) z) z := by
        rw [← B_ps_derivative]
        exact hasDerivAt_partialSum N (B_ps T) z
      refine (hB_deriv.mul h_rpow').congr_deriv ?_
      ring
    have h_nonpos : ∀ z ∈ Set.Ioo (0 : ℝ) x,
        (partialSum N (T ^ 3 * B_ps T) z - T_real z ^ 3 * partialSum (N + 1) (B_ps T) z) *
          (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4) ≤ 0 := by
      intro z hz
      have hz0 : 0 ≤ z := hz.1.le
      have hzR : z < R_val := hz.2.trans hxR
      have hpos_pow : 0 < (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
      refine mul_nonpos_of_nonpos_of_nonneg ?_ hpos_pow.le
      have hT3_le : partialSum N (T ^ 3) z ≤ T_real z ^ 3 := by
        rw [show T ^ 3 = T * (T * T) by ring]
        calc
          partialSum N (T * (T * T)) z
            ≤ partialSum N T z * partialSum N (T * T) z :=
              partialSum_mul_le (fun a _ => (hT a).1) (fun b _ =>
                coeff_mul_nonneg_of_le (fun c _ => (hT c).1) (fun d _ => (hT d).1)) hz0
          _ ≤ partialSum N T z * (partialSum N T z * partialSum N T z) := by
              gcongr
              · exact partialSum_nonneg (fun a _ => (hT a).1) hz0
              · exact partialSum_mul_le (fun c _ => (hT c).1) (fun d _ => (hT d).1) hz0
          _ = partialSum N T z ^ 3 := by ring
          _ ≤ partialSum (N + 1) T z ^ 3 := by
              gcongr
              · exact partialSum_nonneg (fun a _ => (hT a).1) hz0
              · exact partialSum_mono (Nat.le_succ N) (fun a _ => (hT a).1) hz0
          _ ≤ T_real z ^ 3 := by
              gcongr
              · exact partialSum_nonneg (fun a _ => (hT a).1) hz0
              · exact partialSum_T_le_T_real hT0 hTd N hz0 hzR
      have hmul : partialSum N (T ^ 3 * B_ps T) z ≤ T_real z ^ 3 * partialSum (N + 1) (B_ps T) z := by
        calc
          partialSum N (T ^ 3 * B_ps T) z
            ≤ partialSum N (T ^ 3) z * partialSum N (B_ps T) z :=
              partialSum_mul_le (fun a _ => (hT3 a).1) (fun b _ => hb_nonneg b) hz0
          _ ≤ T_real z ^ 3 * partialSum (N + 1) (B_ps T) z :=
              mul_le_mul hT3_le (partialSum_mono (Nat.le_succ N) (fun b _ => hb_nonneg b) hz0)
                (partialSum_nonneg (fun b _ => hb_nonneg b) hz0) (pow_nonneg (T_real_nonneg z) 3)
      linarith
    have h_cont : ContinuousOn h (Set.Icc 0 x) := by
      have h1 : ContinuousOn (partialSum (N + 1) (B_ps T)) (Set.Icc 0 x) :=
        (continuous_finsetSum (Finset.range (N + 1)) fun n _ =>
          continuous_const.mul (continuous_pow n)).continuousOn
      have h2 : ContinuousOn T_real (Set.Icc 0 x) :=
        continuousOn_T_real.mono fun z hz => ⟨hz.1, hz.2.trans_lt hxR⟩
      have h3 : ContinuousOn (fun z : ℝ => (1 + T_real z ^ 4) ^ (-(1 : ℝ) / 4)) (Set.Icc 0 x) := by
        refine ((continuousOn_const.add (h2.pow 4)).rpow continuousOn_const ?_)
        intro z _
        left
        have hpos : 0 < 1 + T_real z ^ 4 := by
          have : 0 ≤ T_real z ^ 4 := pow_nonneg (T_real_nonneg z) 4
          linarith
        exact hpos.ne'
      exact h1.mul h3
    have h_anti : AntitoneOn h (Set.Icc 0 x) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) h_cont
        (fun z hz => by
          rw [interior_Icc] at hz ⊢
          exact (h_deriv z ⟨hz.1, hz.2.trans hxR⟩).hasDerivWithinAt)
        (fun z hz => by
          rw [interior_Icc] at hz
          exact h_nonpos z hz)
    have hhx : h x ≤ 1 := by
      rw [← hh0]
      exact h_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have h1T4 : 0 < 1 + T_real x ^ 4 := by positivity
    calc
      partialSum (N + 1) (B_ps T) x
        = h x * (1 + T_real x ^ 4) ^ ((1 : ℝ) / 4) := by
          dsimp [h]
          rw [mul_assoc, ← Real.rpow_add h1T4]
          norm_num
      _ ≤ 1 * (1 + T_real x ^ 4) ^ ((1 : ℝ) / 4) := by
          gcongr
      _ = (1 + T_real x ^ 4) ^ ((1 : ℝ) / 4) := one_mul _

lemma summable_norm_C_series {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {x : ℝ} (hxR : |x| < R_val) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n C * x ^ n‖) := by
  have hb_sum : Summable (fun n : ℕ => PowerSeries.coeff n (B_ps T) * |x| ^ n) := by
    refine summable_of_sum_range_le (c := (1 + T_real |x| ^ 4) ^ ((1 : ℝ) / 4))
      (fun n => mul_nonneg (by simp [B_ps, b_seq_nonneg T hT0 hTd n]) (pow_nonneg (abs_nonneg x) n))
      fun N => ?_
    rcases N with _ | M
    · simp; exact Real.rpow_nonneg (by positivity) _
    · exact partialSum_B_le hT0 hTd M (abs_nonneg x) hxR
  refine hb_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg x) n)
  simpa [B_ps] using abs_coeff_C_le_b_seq hC0 hT0 hTd hCd n

lemma C_sum_eq {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x < R_val) :
    (∑' n : ℕ, PowerSeries.coeff n C * x ^ n) = (1 + T_real x ^ 4) ^ (-(1 : ℝ) / 4) := by
  let Cs (z : ℝ) : ℝ := ∑' n : ℕ, PowerSeries.coeff n C * z ^ n
  have hCs0 : Cs 0 = 1 := by
    have hc0 : PowerSeries.coeff 0 C = 1 := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hC0
    dsimp [Cs]
    rw [tsum_eq_single 0]
    · simp [hc0]
    · intro n hn; simp [hn]
  have hCs_cont_on : ∀ y ∈ Set.Ico 0 R_val, ContinuousOn Cs (Set.Icc 0 y) := by
    intro y hy
    let r : ℝ := (y + R_val) / 2
    have hyr : y < r := by dsimp [r]; linarith [hy.2]
    have hrR : r < R_val := by dsimp [r]; linarith [hy.2]
    have hr0 : 0 < r := lt_of_le_of_lt hy.1 hyr
    have hu : Summable (fun n : ℕ => ‖PowerSeries.coeff n C * r ^ n‖) :=
      summable_norm_C_series hC0 hT0 hTd hCd (by rw [abs_of_pos hr0]; exact hrR)
    have h_unif := tendstoUniformlyOn_tsum
      (f := fun n z => PowerSeries.coeff n C * z ^ n) (s := Set.Icc 0 y) hu fun n z hz => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz.1, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos hr0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1 (hz.2.trans hyr.le) n) (abs_nonneg _)
    exact h_unif.continuousOn (Eventually.of_forall fun s =>
      (continuous_finsetSum s fun n _ => continuous_const.mul (continuous_pow n)).continuousOn).frequently
  have hCs_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) R_val, HasDerivAt Cs (-(T_real z ^ 3) * Cs z) z := by
    intro z hz
    let r : ℝ := (z + R_val) / 2
    have hzr : z < r := by dsimp [r]; linarith [hz.2]
    have hrR : r < R_val := by dsimp [r]; linarith [hz.2]
    have hr0 : 0 < r := lt_trans hz.1 hzr
    have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz.1]; exact hzr
    have hT3_r : Summable (fun n : ℕ => ‖PowerSeries.coeff n (T ^ 3) * r ^ n‖) := by
      have ht := summable_norm_T_series hT0 hTd (by rw [abs_of_pos hr0]; exact hrR)
      have ht2 := (tsum_mul_ps ht ht).2
      have ht3 := (tsum_mul_ps ht ht2).2
      simpa [show T ^ 3 = T * (T * T) by ring] using ht3
    have hC_r := summable_norm_C_series hC0 hT0 hTd hCd (by rw [abs_of_pos hr0]; exact hrR)
    have hTC_r := (tsum_mul_ps hT3_r hC_r).2
    let u : ℕ → ℝ := fun n => if n = 0 then 0 else ‖PowerSeries.coeff (n - 1) (T ^ 3 * C) * r ^ (n - 1)‖
    have hu : Summable u := by
      rw [← summable_nat_add_iff 1]
      simpa [u] using hTC_r
    have h_ts := hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball (0 : ℝ) r)
      (g := fun n y => PowerSeries.coeff n C * y ^ n)
      (g' := fun n y => PowerSeries.coeff n C * ((n : ℝ) * y ^ (n - 1)))
      hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
      (fun n y _ => (hasDerivAt_pow n y).const_mul _)
      (fun n y hy => by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
        rcases n with _ | m
        · simp [u]
        · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrec : PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1) =
              -PowerSeries.coeff m (T ^ 3 * C) := by
            rw [← PowerSeries.coeff_derivative C m, hCd, neg_mul, map_neg]
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1)),
            abs_pow, abs_mul, abs_pow, abs_of_pos hr0, hcast, ← mul_assoc]
          have hcast_abs : |PowerSeries.coeff (m + 1) C| * ((m : ℝ) + 1) =
              |PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
          rw [hcast_abs, hrec, abs_neg]
          gcongr)
      (Metric.mem_ball_self hr0)
      (summable_norm_C_series hC0 hT0 hTd hCd (by simpa using R_pos)).of_norm
      hz_ball
    change HasDerivAt Cs (∑' n : ℕ, PowerSeries.coeff n C * ((n : ℝ) * z ^ (n - 1))) z at h_ts
    refine h_ts.congr_deriv ?_
    have hz_summable_deriv : Summable (fun n : ℕ => PowerSeries.coeff n C * ((n : ℝ) * z ^ (n - 1))) :=
      hu.of_norm_bounded fun n => by
        rcases n with _ | m
        · simp [u]
        · simp only [u, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hrec : PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1) = -PowerSeries.coeff m (T ^ 3 * C) := by
            rw [← PowerSeries.coeff_derivative C m, hCd, neg_mul, map_neg]
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1)),
            abs_pow, abs_mul, abs_pow, abs_of_pos hr0, hcast, ← mul_assoc]
          have hcast_abs : |PowerSeries.coeff (m + 1) C| * ((m : ℝ) + 1) =
              |PowerSeries.coeff (m + 1) C * ((m : ℝ) + 1)| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
          rw [hcast_abs, hrec, abs_neg]
          gcongr
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz_ball
          exact hz_ball.le
    rw [hz_summable_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    have hT_z := summable_norm_T_series hT0 hTd (by rw [abs_of_pos hz.1]; exact hz.2)
    have hT2_z := tsum_mul_ps hT_z hT_z
    have hT3_z := tsum_mul_ps hT_z hT2_z.2
    have hC_z := summable_norm_C_series hC0 hT0 hTd hCd (by rw [abs_of_pos hz.1]; exact hz.2)
    have hT3C_z := tsum_mul_ps (by simpa [show T ^ 3 = T * (T * T) by ring] using hT3_z.2) hC_z
    have hshift : (fun n : ℕ => PowerSeries.coeff (n + 1) C * (((n + 1 : ℕ) : ℝ) * z ^ n)) =
        fun n : ℕ => -(PowerSeries.coeff n (T ^ 3 * C) * z ^ n) := by
      ext n
      have hrec : PowerSeries.coeff (n + 1) C * ((n : ℝ) + 1) = -PowerSeries.coeff n (T ^ 3 * C) := by
        rw [← PowerSeries.coeff_derivative C n, hCd, neg_mul, map_neg]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [← mul_assoc, hcast, hrec]
      ring
    rw [hshift, tsum_neg, show T ^ 3 * C = T * (T * T) * C by ring, ← hT3C_z.1]
    have hT3_val : (∑' n : ℕ, PowerSeries.coeff n (T ^ 3) * z ^ n) = T_real z ^ 3 := by
      rw [show T ^ 3 = T * (T * T) by ring, ← hT3_z.1, ← hT2_z.1,
        T_sum_eq_T_real hT0 hTd hz.1.le hz.2]
      ring
    rw [← show T ^ 3 = T * (T * T) by ring, hT3_val]
    dsimp [Cs]
    ring
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · change Cs 0 = (1 + T_real 0 ^ 4) ^ (-(1 : ℝ) / 4)
    rw [hCs0, T_real_zero]
    norm_num
  · let q (z : ℝ) : ℝ := Cs z ^ 4 * (1 + T_real z ^ 4)
    have hq0 : q 0 = 1 := by simp [q, hCs0, T_real_zero]
    have hq_cont : ContinuousOn q (Set.Icc 0 x) := by
      have hc := hCs_cont_on x ⟨hx0, hxR⟩
      have ht : ContinuousOn T_real (Set.Icc 0 x) :=
        continuousOn_T_real.mono fun z hz => ⟨hz.1, hz.2.trans_lt hxR⟩
      exact (hc.pow 4).mul (continuousOn_const.add (ht.pow 4))
    have hq_deriv : ∀ z ∈ Set.Ioo 0 x, HasDerivWithinAt q 0 (Set.Ioo 0 x) z := by
      intro z hz
      have hzR : z ∈ Set.Ioo 0 R_val := ⟨hz.1, hz.2.trans hxR⟩
      have h1 : HasDerivAt (fun y => Cs y ^ 4) (4 * Cs z ^ 3 * (-(T_real z ^ 3) * Cs z)) z :=
        (hasDerivAt_pow 4 (Cs z)).comp z (hCs_deriv z hzR)
      have h2 : HasDerivAt (fun y => 1 + T_real y ^ 4) (4 * T_real z ^ 3 * (1 + T_real z ^ 4)) z := by
        simpa [mul_assoc] using ((hasDerivAt_pow 4 (T_real z)).comp z (hasDerivAt_T_real hzR.1 hzR.2)).const_add 1
      refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
      ring
    have h_mono : MonotoneOn q (Set.Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hq_cont
        (fun z hz => by
          rw [interior_Icc] at hz ⊢
          exact hq_deriv z hz)
        (fun _ _ => le_rfl)
    have h_anti : AntitoneOn q (Set.Icc 0 x) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x) hq_cont
        (fun z hz => by
          rw [interior_Icc] at hz ⊢
          exact hq_deriv z hz)
        (fun _ _ => le_rfl)
    have hqx : ∀ z ∈ Set.Icc 0 x, q z = 1 := fun z hz => by
      have h1 := h_mono ⟨le_rfl, hx0⟩ hz hz.1
      have h2 := h_anti ⟨le_rfl, hx0⟩ hz hz.1
      linarith [hq0]
    have hCs_pos : 0 < Cs x := by
      by_contra hle
      push Not at hle
      have h_ne : ∀ z ∈ Set.Icc 0 x, Cs z ≠ 0 := fun z hz heq => by
        have h1 := hqx z hz
        simp [q, heq] at h1
      have hlt : Cs x < 0 := lt_of_le_of_ne hle (h_ne x ⟨hx0, le_rfl⟩)
      have h0_mem : (0 : ℝ) ∈ Set.Icc (Cs x) (Cs 0) := ⟨hlt.le, by norm_num [hCs0]⟩
      obtain ⟨z, hz, hzz⟩ := intermediate_value_Icc' hx0 (hCs_cont_on x ⟨hx0, hxR⟩) h0_mem
      exact h_ne z hz hzz
    have h1T4_pos : 0 < 1 + T_real x ^ 4 := by positivity
    have h_rpow_pos : 0 < (1 + T_real x ^ 4) ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos h1T4_pos _
    apply (pow_left_inj₀ hCs_pos.le h_rpow_pos.le (by decide : (4 : ℕ) ≠ 0)).1
    have hrpow4 : ((1 + T_real x ^ 4) ^ (-(1 : ℝ) / 4)) ^ 4 = (1 + T_real x ^ 4)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1T4_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hrpow4]
    have hqx1 := hqx x ⟨hx0, le_rfl⟩
    dsimp [q] at hqx1
    field_simp [h1T4_pos.ne']
    exact hqx1

noncomputable def f_series (C : PowerSeries ℝ) (y : ℂ) : ℂ :=
  ∑' k : ℕ, ((PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) : ℝ) : ℂ) * y ^ k

lemma summable_f_series {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ => ((PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) : ℝ) : ℂ) * y ^ k) := by
  let r : ℝ := (‖y‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg y]
  have hr1 : r < 1 := by dsimp [r]; linarith
  let x : ℝ := R_val * r ^ ((1 : ℝ) / 4)
  have hx0 : 0 ≤ x := mul_nonneg R_pos.le (Real.rpow_nonneg hr0.le _)
  have hr_rpow_lt : r ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one hr0.le hr1 (by norm_num)
  have hxR : x < R_val := by
    dsimp [x]
    simpa using mul_lt_mul_of_pos_left hr_rpow_lt R_pos
  have hx4 : x ^ 4 = R_val ^ 4 * r := by
    dsimp [x]
    rw [mul_pow, ← Real.rpow_natCast (r ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hr0.le]
    norm_num
  have hC_sum := summable_norm_C_series hC0 hT0 hTd hCd (by rw [abs_of_nonneg hx0]; exact hxR)
  have h_sub : Summable (fun k : ℕ => ‖PowerSeries.coeff (4 * k) C * x ^ (4 * k)‖) :=
    hC_sum.comp_injective (fun a b hab => by omega)
  refine .of_norm_bounded h_sub fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos R_pos, norm_pow,
    Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0, pow_mul R_val 4 k, pow_mul x 4 k, hx4,
    mul_pow (R_val ^ 4) r k, ← pow_mul R_val 4 k, mul_assoc]
  have hy_le : ‖y‖ ≤ r := by dsimp [r]; linarith
  have hR_nn : 0 ≤ R_val ^ (4 * k) := pow_nonneg R_pos.le _
  gcongr

lemma hasFPowerSeriesOnBall_f_series {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C) :
    HasFPowerSeriesOnBall (f_series C)
      (.ofScalars ℂ fun k : ℕ => ((PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) : ℝ) : ℂ)) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    have hc : ‖(r : ℂ)‖ < 1 := by simpa using hr
    simpa [norm_mul, mul_comm] using (summable_f_series hC0 hT0 hTd hCd hc).norm
  · exact zero_lt_one
  · intro z hz
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hz
    simpa [f_series, mul_comm] using (summable_f_series hC0 hT0 hTd hCd hz).hasSum

lemma f_series_eq_real {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {x : ℝ} (hx1 : F_antideriv 1 < x) (hxR : x < R_val) :
    let w : ℝ := (T_real x)⁻¹
    let y : ℝ := (x / R_val) ^ 4
    0 < w ∧ w < 1 ∧ 0 < y ∧ y < 1 ∧
      G_r w = R_val * (1 - y ^ ((1 : ℝ) / 4)) ∧
      f_series C (y : ℂ) = ((w * (1 + w ^ 4) ^ (-(1 : ℝ) / 4) : ℝ) : ℂ) := by
  have hx0 : 0 < x := lt_of_le_of_lt (F_antideriv_nonneg (t := 1) (by norm_num)) hx1
  have hT_gt1 : 1 < T_real x := T_real_gt_one_of_gt_F_one hx1 hxR
  let w : ℝ := (T_real x)⁻¹
  let y : ℝ := (x / R_val) ^ 4
  have hw0 : 0 < w := inv_pos.2 (by linarith)
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ hT_gt1
  have hy0 : 0 < y := pow_pos (div_pos hx0 R_pos) 4
  have hy1 : y < 1 := pow_lt_one₀ (div_nonneg hx0.le R_pos.le) ((div_lt_one R_pos).2 hxR) (by decide)
  have hy_rpow : y ^ ((1 : ℝ) / 4) = x / R_val := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hx0.le R_pos.le)]
    norm_num
  have hG : G_r w = R_val * (1 - y ^ ((1 : ℝ) / 4)) := by
    rw [hy_rpow, ← R_sub_F_inv_eq_G_r hw0 hw1, one_div, inv_inv, F_antideriv_T_real hx0.le hxR]
    have hR0 : R_val ≠ 0 := R_pos.ne'
    field_simp [hR0]
  have hf_real : f_series C (y : ℂ) = (((∑' n : ℕ, PowerSeries.coeff n C * x ^ n) : ℝ) : ℂ) := by
    have hC_sum := (summable_norm_C_series hC0 hT0 hTd hCd (by rw [abs_of_pos hx0]; exact hxR)).of_norm
    have h_tsum_split : (∑' n : ℕ, PowerSeries.coeff n C * x ^ n) =
        ∑' k : ℕ, PowerSeries.coeff (4 * k) C * x ^ (4 * k) := by
      have hsub : Summable (fun k : ℕ => PowerSeries.coeff (4 * k) C * x ^ (4 * k)) :=
        hC_sum.comp_injective (fun a b hab => by omega)
      have h_part : ∀ N : ℕ, (∑ n ∈ Finset.range (4 * N), PowerSeries.coeff n C * x ^ n) =
          ∑ k ∈ Finset.range N, PowerSeries.coeff (4 * k) C * x ^ (4 * k) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          conv_lhs =>
            rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, Finset.sum_range_succ]
          rw [ih, Finset.sum_range_succ]
          have h1 : PowerSeries.coeff (4 * N + 1) C = 0 := C_coeffs_mod hC0 hT0 hTd hCd _ (by omega)
          have h2 : PowerSeries.coeff (4 * N + 2) C = 0 := C_coeffs_mod hC0 hT0 hTd hCd _ (by omega)
          have h3 : PowerSeries.coeff (4 * N + 3) C = 0 := C_coeffs_mod hC0 hT0 hTd hCd _ (by omega)
          rw [h1, h2, h3]
          ring
      have hL := hC_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 4 * N) tendsto_id)
      have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (4 * N), PowerSeries.coeff n C * x ^ n)
          atTop (𝓝 (∑' k : ℕ, PowerSeries.coeff (4 * k) C * x ^ (4 * k))) := by
        simpa [h_part] using hsub.hasSum.tendsto_sum_nat
      exact tendsto_nhds_unique hL hR
    rw [h_tsum_split]
    unfold f_series
    have h_term : ∀ k : ℕ, ((PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) : ℝ) : ℂ) * (y : ℂ) ^ k =
        ((PowerSeries.coeff (4 * k) C * x ^ (4 * k) : ℝ) : ℂ) := fun k => by
      push_cast
      have hRy : (R_val ^ (4 * k) : ℝ) * y ^ k = x ^ (4 * k) := by
        dsimp [y]
        rw [pow_mul R_val 4 k, ← mul_pow (R_val ^ 4) _ k, div_pow, mul_div_cancel₀ _ (pow_ne_zero 4 R_pos.ne'),
          ← pow_mul]
      exact_mod_cast (by
        calc
          PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) * y ^ k
            = PowerSeries.coeff (4 * k) C * (R_val ^ (4 * k) * y ^ k) := by ring
          _ = PowerSeries.coeff (4 * k) C * x ^ (4 * k) := by rw [hRy])
    simp_rw [h_term]
    exact (Complex.ofReal_tsum (fun k : ℕ => PowerSeries.coeff (4 * k) C * x ^ (4 * k))).symm
  have hC_val := C_sum_eq hC0 hT0 hTd hCd hx0.le hxR
  have hw_id : w * (1 + w ^ 4) ^ (-(1 : ℝ) / 4) = (1 + T_real x ^ 4) ^ (-(1 : ℝ) / 4) := by
    have hT0' : 0 < T_real x := by linarith
    have h1T : 0 < 1 + T_real x ^ 4 := by positivity
    have h_eq : (1 + w ^ 4) = (1 + T_real x ^ 4) * T_real x ^ (-4 : ℤ) := by
      dsimp [w]
      have hTne : T_real x ≠ 0 := hT0'.ne'
      field_simp [hTne]
      ring
    have h_pow : (1 + w ^ 4) ^ (-(1 : ℝ) / 4) =
        (1 + T_real x ^ 4) ^ (-(1 : ℝ) / 4) * T_real x := by
      have h_eq' : (1 + w ^ 4) = (1 + T_real x ^ 4) * (T_real x ^ (-4 : ℝ)) := by
        simpa [Real.rpow_neg hT0'.le] using h_eq
      rw [h_eq', Real.mul_rpow h1T.le (Real.rpow_nonneg hT0'.le _), ← Real.rpow_mul hT0'.le]
      norm_num
    rw [h_pow]
    dsimp [w]
    field_simp [hT0'.ne']
  dsimp
  rw [hf_real, hC_val, hw_id]
  exact ⟨hw0, hw1, hy0, hy1, hG, rfl⟩

end SectionB

section SectionC

noncomputable def bin_real (s : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (-s + (j : ℝ))) / (k.factorial : ℝ)

lemma bin_real_zero (s : ℝ) : bin_real s 0 = 1 := by
  simp [bin_real]

lemma bin_real_one (s : ℝ) : bin_real s 1 = -s := by
  simp [bin_real]

lemma bin_real_two (s : ℝ) : bin_real s 2 = (-s) * (-s + 1) / 2 := by
  simp [bin_real, Finset.prod_range_succ, Nat.factorial]

lemma one_sub_cpow_hasFPowerSeriesOnBall (s : ℝ) :
    HasFPowerSeriesOnBall (fun y : ℂ => (1 - y) ^ (s : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ => (bin_real s k : ℂ)) 0 1 := by
  have h0 : HasFPowerSeriesOnBall (fun x : ℂ => (1 + x) ^ (s : ℂ))
      (_root_.binomialSeries ℂ (s : ℂ)) (-0) 1 := by
    simpa using Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (s : ℂ))
  have h1 := h0.compContinuousLinearMap (u := -ContinuousLinearMap.id ℂ ℂ) (x := (0 : ℂ))
  have h_prod : ∀ k : ℕ,
      (Polynomial.smeval (descPochhammer ℤ k) (s : ℂ)) * (-1 : ℂ) ^ k =
        ∏ j ∈ Finset.range k, (-(s : ℂ) + (j : ℂ)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_succ, Finset.prod_range_succ]
      simp only [pow_zero, one_mul, nsmul_eq_mul, mul_one]
      calc
        Polynomial.smeval (descPochhammer ℤ m) (s : ℂ) * ((s : ℂ) - (m : ℂ)) *
            ((-1 : ℂ) ^ m * (-1))
          = (Polynomial.smeval (descPochhammer ℤ m) (s : ℂ) * (-1 : ℂ) ^ m) *
              (-(s : ℂ) + (m : ℂ)) := by ring
        _ = (∏ j ∈ Finset.range m, (-(s : ℂ) + (j : ℂ))) * (-(s : ℂ) + (m : ℂ)) := by
            rw [ih]
  have hcoeff : ∀ k : ℕ, (-1 : ℂ) ^ k * Ring.choose (s : ℂ) k = (bin_real s k : ℂ) := by
    intro k
    have hk_nz : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    apply mul_left_cancel₀ hk_nz
    have hpoch := Ring.descPochhammer_eq_factorial_smul_choose (s : ℂ) k
    have h_eq : (k.factorial : ℂ) * ((-1 : ℂ) ^ k * Ring.choose (s : ℂ) k) =
        (Polynomial.smeval (descPochhammer ℤ k) (s : ℂ)) * (-1 : ℂ) ^ k := by
      rw [mul_comm ((-1 : ℂ) ^ k), ← mul_assoc, ← nsmul_eq_mul, ← hpoch]
    rw [h_eq, h_prod k]
    unfold bin_real
    push_cast
    field_simp [hk_nz]
  have hseries : ((_root_.binomialSeries ℂ (s : ℂ)).compContinuousLinearMap
        (-ContinuousLinearMap.id ℂ ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ fun k : ℕ => (bin_real s k : ℂ) := by
    rw [_root_.binomialSeries, FormalMultilinearSeries.ofScalars_comp_neg_id]
    congr 1
    ext k
    exact hcoeff k
  have hnorm : (1 : ENNReal) / ‖(-ContinuousLinearMap.id ℂ ℂ)‖ₑ = 1 := by
    simp only [enorm_neg]
    rw [← enorm_norm]
    simp
  rw [hnorm, hseries] at h1
  simpa [Function.comp_def, ← sub_eq_add_neg] using h1

lemma one_sub_cpow_hasSum {s : ℝ} {h : ℂ} (hh : ‖h‖ < 1) :
    HasSum (fun k : ℕ => (bin_real s k : ℂ) * h ^ k) ((1 - h) ^ (s : ℂ)) := by
  have hfp := one_sub_cpow_hasFPowerSeriesOnBall s
  have hz : h ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    exact hh
  simpa [mul_comm] using hfp.hasSum hz

noncomputable def G_tilde (s : ℂ) : ℂ :=
  ∑' m : ℕ, ((3 * (-1 : ℂ) ^ m) / (4 * (m : ℂ) + 3)) * s ^ m

lemma summable_G_tilde {s : ℂ} (hs : ‖s‖ < 1) :
    Summable (fun m : ℕ => ((3 * (-1 : ℂ) ^ m) / (4 * (m : ℂ) + 3)) * s ^ m) := by
  have hg : Summable (fun m : ℕ => ‖s‖ ^ m) := summable_geometric_of_lt_one (norm_nonneg s) hs
  refine .of_norm_bounded hg fun m => ?_
  have hden : ‖4 * (m : ℂ) + 3‖ = 4 * (m : ℝ) + 3 := by
    rw [show 4 * (m : ℂ) + 3 = ((4 * (m : ℝ) + 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnum : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    hden, hnum, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_pow]
  have hle : (3 : ℝ) / (4 * (m : ℝ) + 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) m) hle

lemma G_tilde_zero : G_tilde 0 = 1 := by
  unfold G_tilde
  rw [tsum_eq_single 0]
  · norm_num
  · intro m hm; simp [hm]

lemma hasFPowerSeriesOnBall_G_tilde :
    HasFPowerSeriesOnBall G_tilde
      (.ofScalars ℂ fun m : ℕ => (3 * (-1 : ℂ) ^ m) / (4 * (m : ℂ) + 3)) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    have hc : ‖(r : ℂ)‖ < 1 := by simpa using hr
    simpa [norm_mul, mul_comm] using (summable_G_tilde hc).norm
  · exact zero_lt_one
  · intro z hz
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hz
    simpa [G_tilde, mul_comm] using (summable_G_tilde hz).hasSum

lemma analyticAt_G_tilde : AnalyticAt ℂ G_tilde 0 :=
  hasFPowerSeriesOnBall_G_tilde.analyticAt

lemma three_mul_G_c_eq {w : ℂ} (hw : ‖w‖ < 1) :
    3 * G_c w = w ^ 3 * G_tilde (w ^ 4) := by
  have hw4 : ‖w ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) hw (by decide)
  unfold G_c G_tilde
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [pow_add, pow_mul, ← pow_mul]
  ring

noncomputable def Ψ (w : ℂ) : ℂ :=
  w * Complex.exp ((1 / 3 : ℂ) * Complex.log (G_tilde (w ^ 4)))

lemma analyticAt_Ψ : AnalyticAt ℂ Ψ 0 := by
  have hp4 : AnalyticAt ℂ (fun w : ℂ => w ^ 4) 0 := analyticAt_id.pow 4
  have hcomp : AnalyticAt ℂ (fun w : ℂ => G_tilde (w ^ 4)) 0 := by
    simpa [Function.comp_def] using analyticAt_G_tilde.comp_of_eq hp4 (by norm_num)
  have hmem : G_tilde ((0 : ℂ) ^ 4) ∈ Complex.slitPlane := by
    simp [G_tilde_zero]
  exact analyticAt_id.mul (analyticAt_const.mul (hcomp.clog hmem)).cexp

lemma Ψ_zero : Ψ 0 = 0 := by
  simp [Ψ]

lemma hasDerivAt_Ψ_zero : HasDerivAt Ψ 1 0 := by
  have h_in : AnalyticAt ℂ (fun w : ℂ => Complex.exp ((1 / 3 : ℂ) * Complex.log (G_tilde (w ^ 4)))) 0 := by
    have hp4 : AnalyticAt ℂ (fun w : ℂ => w ^ 4) 0 := analyticAt_id.pow 4
    have hcomp : AnalyticAt ℂ (fun w : ℂ => G_tilde (w ^ 4)) 0 := by
      simpa [Function.comp_def] using analyticAt_G_tilde.comp_of_eq hp4 (by norm_num)
    exact (analyticAt_const.mul (hcomp.clog (by simp [G_tilde_zero]))).cexp
  have h_mul := (hasDerivAt_id (0 : ℂ)).mul h_in.differentiableAt.hasDerivAt
  refine h_mul.congr_deriv ?_
  simp [G_tilde_zero]

lemma hasStrictDerivAt_Ψ_zero : HasStrictDerivAt Ψ 1 0 := by
  obtain ⟨p, hp⟩ := analyticAt_Ψ
  have hsd := hp.hasStrictDerivAt
  rw [← hp.deriv, hasDerivAt_Ψ_zero.deriv] at hsd
  exact hsd

lemma Ψ_cube_near_zero : ∀ᶠ w in 𝓝 (0 : ℂ), Ψ w ^ 3 = 3 * G_c w := by
  have hcont : ContinuousAt (fun w : ℂ => G_tilde (w ^ 4)) 0 :=
    (analyticAt_G_tilde.comp_of_eq (analyticAt_id.pow 4) (by norm_num)).continuousAt
  have hev_nz : ∀ᶠ w in 𝓝 (0 : ℂ), G_tilde (w ^ 4) ≠ 0 :=
    hcont.eventually_ne (by simp [G_tilde_zero])
  have hev_ball : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 1 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    exact Filter.mem_of_superset hball fun w hw => by simpa using hw
  filter_upwards [hev_nz, hev_ball] with w hnz hw
  unfold Ψ
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h3 : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (G_tilde (w ^ 4))) =
      Complex.log (G_tilde (w ^ 4)) := by norm_num; ring
  rw [h3, Complex.exp_log hnz, three_mul_G_c_eq hw]

lemma h_sderiv_Ψ :
    HasStrictFDerivAt Ψ (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 : ℂ) one_ne_zero) :
      ℂ →L[ℂ] ℂ) 0 :=
  hasStrictDerivAt_Ψ_zero.hasStrictFDerivAt_equiv one_ne_zero

noncomputable def eΨ : OpenPartialHomeomorph ℂ ℂ :=
  h_sderiv_Ψ.toOpenPartialHomeomorph Ψ

lemma zero_mem_eΨ_source : (0 : ℂ) ∈ eΨ.source :=
  h_sderiv_Ψ.mem_toOpenPartialHomeomorph_source

lemma zero_mem_eΨ_target : (0 : ℂ) ∈ eΨ.target := by
  simpa [Ψ_zero, eΨ] using h_sderiv_Ψ.image_mem_toOpenPartialHomeomorph_target

lemma eΨ_symm_zero : eΨ.symm 0 = 0 := by
  have h := eΨ.left_inv zero_mem_eΨ_source
  simpa [eΨ, Ψ_zero] using h

lemma analyticAt_eΨ_symm : AnalyticAt ℂ eΨ.symm 0 := by
  have hfderiv : fderiv ℂ Ψ 0 =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 : ℂ) one_ne_zero) : ℂ →L[ℂ] ℂ) :=
    h_sderiv_Ψ.hasFDerivAt.fderiv
  have ha : AnalyticAt ℂ Ψ (eΨ.symm 0) := by rw [eΨ_symm_zero]; exact analyticAt_Ψ
  have hf : fderiv ℂ Ψ (eΨ.symm 0) =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 : ℂ) one_ne_zero) : ℂ →L[ℂ] ℂ) := by
    rw [eΨ_symm_zero]; exact hfderiv
  exact eΨ.analyticAt_symm zero_mem_eΨ_target ha hf

lemma hasStrictDerivAt_eΨ_symm : HasStrictDerivAt eΨ.symm 1 0 := by
  have h0 : HasStrictDerivAt eΨ 1 (eΨ.symm 0) := by
    rw [eΨ_symm_zero]
    exact hasStrictDerivAt_Ψ_zero
  simpa using eΨ.hasStrictDerivAt_symm zero_mem_eΨ_target one_ne_zero h0

noncomputable def Φ (h : ℂ) : ℂ :=
  ∑' m : ℕ, ((-4 : ℂ) * (bin_real (1 / 4) (m + 1) : ℂ)) * h ^ m

lemma summable_Φ {h : ℂ} (hh : ‖h‖ < 1) :
    Summable (fun m : ℕ => ((-4 : ℂ) * (bin_real (1 / 4) (m + 1) : ℂ)) * h ^ m) := by
  let r : ℝ := (‖h‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg h]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h_orig : Summable (fun k : ℕ => (bin_real (1 / 4) k : ℂ) * (r : ℂ) ^ k) :=
    (one_sub_cpow_hasSum (s := 1 / 4) (by simpa [Real.norm_of_nonneg hr0.le] using hr1)).summable
  have h_shift : Summable (fun m : ℕ =>
      ((-4 : ℂ) * (bin_real (1 / 4) (m + 1) : ℂ)) * (r : ℂ) ^ (m + 1)) := by
    rw [← summable_nat_add_iff 1] at h_orig
    simpa [mul_assoc] using h_orig.mul_left (-4 : ℂ)
  refine .of_norm_bounded (h_shift.norm.mul_left r⁻¹) fun m => ?_
  have hr_ne : r ≠ 0 := hr0.ne'
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hr_eq : r⁻¹ * (‖(-4 : ℂ)‖ * ‖bin_real (1 / 4) (m + 1)‖ * r ^ (m + 1)) =
      ‖(-4 : ℂ)‖ * ‖bin_real (1 / 4) (m + 1)‖ * r ^ m := by
    rw [pow_succ]
    field_simp [hr_ne]
  rw [hr_eq]
  have hy_le : ‖h‖ ≤ r := by dsimp [r]; linarith
  gcongr

lemma Φ_zero : Φ 0 = 1 := by
  unfold Φ
  rw [tsum_eq_single 0]
  · simp [bin_real_one]
  · intro m hm; simp [hm]

lemma hasFPowerSeriesOnBall_Φ :
    HasFPowerSeriesOnBall Φ
      (.ofScalars ℂ fun m : ℕ => (-4 : ℂ) * (bin_real (1 / 4) (m + 1) : ℂ)) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    have hc : ‖(r : ℂ)‖ < 1 := by simpa using hr
    simpa [norm_mul, mul_comm] using (summable_Φ hc).norm
  · exact zero_lt_one
  · intro z hz
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hz
    simpa [Φ, mul_comm] using (summable_Φ hz).hasSum

lemma analyticAt_Φ : AnalyticAt ℂ Φ 0 :=
  hasFPowerSeriesOnBall_Φ.analyticAt

lemma three_R_one_sub_eq {h : ℂ} (hh : ‖h‖ < 1) :
    3 * (R_val : ℂ) * (1 - (1 - h) ^ ((1 / 4 : ℝ) : ℂ)) = (d_val : ℂ) * h * Φ h := by
  have hs := one_sub_cpow_hasSum (s := 1 / 4) hh
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, bin_real_zero]
  simp only [pow_zero, mul_one, Complex.ofReal_one]
  have hshift : (∑' m : ℕ, (bin_real (1 / 4) (m + 1) : ℂ) * h ^ (m + 1)) =
      (-1 / 4 : ℂ) * h * Φ h := by
    unfold Φ
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_succ]
    ring
  rw [show (1 : ℂ) - (1 + ∑' m : ℕ, (bin_real (1 / 4) (m + 1) : ℂ) * h ^ (m + 1)) =
      -(∑' m : ℕ, (bin_real (1 / 4) (m + 1) : ℂ) * h ^ (m + 1)) by ring, hshift]
  have hd : (d_val : ℂ) = 3 * (R_val : ℂ) / 4 := by
    unfold d_val; push_cast; ring
  rw [hd]
  ring

noncomputable def a_val : ℂ := ((d_val ^ ((1 : ℝ) / 3) : ℝ) : ℂ)

lemma a_val_ne_zero : a_val ≠ 0 := by
  unfold a_val
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos d_pos _).ne'

lemma a_val_cube : a_val ^ 3 = (d_val : ℂ) := by
  unfold a_val
  rw [← Complex.ofReal_pow, ← Real.rpow_natCast (d_val ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul d_pos.le]
  norm_num

noncomputable def Θ (u : ℂ) : ℂ :=
  a_val * u * Complex.exp ((1 / 3 : ℂ) * Complex.log (Φ (u ^ 3)))

lemma analyticAt_Θ : AnalyticAt ℂ Θ 0 := by
  have hp3 : AnalyticAt ℂ (fun u : ℂ => u ^ 3) 0 := analyticAt_id.pow 3
  have hcomp : AnalyticAt ℂ (fun u : ℂ => Φ (u ^ 3)) 0 := by
    simpa [Function.comp_def] using analyticAt_Φ.comp_of_eq hp3 (by norm_num)
  exact (analyticAt_const.mul analyticAt_id).mul
    ((analyticAt_const.mul (hcomp.clog (by simp [Φ_zero]))).cexp)

lemma Θ_zero : Θ 0 = 0 := by
  simp [Θ]

lemma hasDerivAt_Θ_zero : HasDerivAt Θ a_val 0 := by
  have h_in : AnalyticAt ℂ (fun u : ℂ => Complex.exp ((1 / 3 : ℂ) * Complex.log (Φ (u ^ 3)))) 0 := by
    have hp3 : AnalyticAt ℂ (fun u : ℂ => u ^ 3) 0 := analyticAt_id.pow 3
    have hcomp : AnalyticAt ℂ (fun u : ℂ => Φ (u ^ 3)) 0 := by
      simpa [Function.comp_def] using analyticAt_Φ.comp_of_eq hp3 (by norm_num)
    exact (analyticAt_const.mul (hcomp.clog (by simp [Φ_zero]))).cexp
  have h_mul := ((hasDerivAt_id (0 : ℂ)).const_mul a_val).mul h_in.differentiableAt.hasDerivAt
  refine h_mul.congr_deriv ?_
  simp [Φ_zero]

lemma Θ_cube_near_zero :
    ∀ᶠ u in 𝓝 (0 : ℂ), Θ u ^ 3 = 3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) := by
  have hcont : ContinuousAt (fun u : ℂ => Φ (u ^ 3)) 0 :=
    (analyticAt_Φ.comp_of_eq (analyticAt_id.pow 3) (by norm_num)).continuousAt
  have hev_nz : ∀ᶠ u in 𝓝 (0 : ℂ), Φ (u ^ 3) ≠ 0 :=
    hcont.eventually_ne (by simp [Φ_zero])
  have hev_ball : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ < 1 := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
    exact Filter.mem_of_superset hball fun u hu => by simpa using hu
  filter_upwards [hev_nz, hev_ball] with u hnz hu
  have hu3 : ‖u ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg u) hu (by decide)
  unfold Θ
  rw [mul_pow, mul_pow, a_val_cube, ← Complex.exp_nat_mul]
  have h3 : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (Φ (u ^ 3))) =
      Complex.log (Φ (u ^ 3)) := by norm_num; ring
  rw [h3, Complex.exp_log hnz, three_R_one_sub_eq hu3]

noncomputable def w_cusp (u : ℂ) : ℂ := eΨ.symm (Θ u)

lemma analyticAt_w_cusp : AnalyticAt ℂ w_cusp 0 :=
  analyticAt_eΨ_symm.comp_of_eq analyticAt_Θ Θ_zero

lemma w_cusp_zero : w_cusp 0 = 0 := by
  simp [w_cusp, Θ_zero, eΨ_symm_zero]

lemma hasDerivAt_w_cusp_zero : HasDerivAt w_cusp a_val 0 := by
  have h1 := hasStrictDerivAt_eΨ_symm.hasDerivAt
  rw [← Θ_zero] at h1
  have hc := h1.comp (0 : ℂ) hasDerivAt_Θ_zero
  change HasDerivAt w_cusp (1 * a_val) 0 at hc
  simpa using hc

noncomputable def C_cusp (u : ℂ) : ℂ :=
  w_cusp u * Complex.exp (-(1 / 4 : ℂ) * Complex.log (1 + w_cusp u ^ 4))

lemma analyticAt_C_cusp : AnalyticAt ℂ C_cusp 0 := by
  have hw4 : AnalyticAt ℂ (fun u : ℂ => 1 + w_cusp u ^ 4) 0 :=
    analyticAt_const.add (analyticAt_w_cusp.pow 4)
  have hmem : 1 + w_cusp 0 ^ 4 ∈ Complex.slitPlane := by
    simp [w_cusp_zero]
  exact analyticAt_w_cusp.mul (analyticAt_const.mul (hw4.clog hmem)).cexp

lemma G_c_w_cusp_near_zero :
    ∀ᶠ u in 𝓝 (0 : ℂ), 3 * G_c (w_cusp u) = 3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) := by
  have hev_tgt : ∀ᶠ u in 𝓝 (0 : ℂ), Θ u ∈ eΨ.target :=
    analyticAt_Θ.continuousAt.eventually_mem (eΨ.open_target.mem_nhds (by rw [Θ_zero]; exact zero_mem_eΨ_target))
  have hev_Ψ : ∀ᶠ u in 𝓝 (0 : ℂ), Ψ (w_cusp u) ^ 3 = 3 * G_c (w_cusp u) := by
    have hcont : ContinuousAt w_cusp 0 := analyticAt_w_cusp.continuousAt
    have hΨ := Ψ_cube_near_zero
    rw [← w_cusp_zero] at hΨ
    exact hcont.eventually hΨ
  filter_upwards [hev_tgt, hev_Ψ, Θ_cube_near_zero] with u hu_tgt hu_Ψ hu_Θ
  have heq : Ψ (w_cusp u) = Θ u := by
    change eΨ (eΨ.symm (Θ u)) = Θ u
    exact eΨ.right_inv hu_tgt
  rw [← hu_Ψ, heq, hu_Θ]

end SectionC

section SectionD

lemma norm_tsum_tail_le {c : ℕ → ℂ} {r : ℝ} (hr0 : 0 < r) (K : ℕ)
    (h_sum : Summable (fun n : ℕ => ‖c n‖ * r ^ n)) {h : ℂ} (hh : ‖h‖ ≤ r) :
    Summable (fun m : ℕ => c (m + K) * h ^ (m + K)) ∧
      ‖∑' m : ℕ, c (m + K) * h ^ (m + K)‖ ≤
        ((∑' m : ℕ, ‖c (m + K)‖ * r ^ (m + K)) / r ^ K) * ‖h‖ ^ K := by
  have h_shift : Summable (fun m : ℕ => ‖c (m + K)‖ * r ^ (m + K)) :=
    (summable_nat_add_iff K).2 h_sum
  have h_dom : Summable (fun m : ℕ => (‖c (m + K)‖ * r ^ (m + K)) * (‖h‖ ^ K / r ^ K)) :=
    h_shift.mul_right _
  have h_le : ∀ m : ℕ, ‖c (m + K) * h ^ (m + K)‖ ≤
      (‖c (m + K)‖ * r ^ (m + K)) * (‖h‖ ^ K / r ^ K) := fun m => by
    rw [norm_mul, norm_pow]
    have hrK : r ^ K ≠ 0 := (pow_pos hr0 K).ne'
    have heq : (‖c (m + K)‖ * r ^ (m + K)) * (‖h‖ ^ K / r ^ K) =
        ‖c (m + K)‖ * r ^ m * ‖h‖ ^ K := by
      rw [pow_add]
      field_simp [hrK]
    rw [heq, pow_add, ← mul_assoc]
    gcongr
  have h_norm_sum : Summable (fun m : ℕ => ‖c (m + K) * h ^ (m + K)‖) :=
    h_dom.of_nonneg_of_le (fun _ => norm_nonneg _) h_le
  refine ⟨h_norm_sum.of_norm, ?_⟩
  calc
    ‖∑' m : ℕ, c (m + K) * h ^ (m + K)‖
      ≤ ∑' m : ℕ, ‖c (m + K) * h ^ (m + K)‖ := norm_tsum_le_tsum_norm h_norm_sum
    _ ≤ ∑' m : ℕ, (‖c (m + K)‖ * r ^ (m + K)) * (‖h‖ ^ K / r ^ K) :=
        h_norm_sum.tsum_le_tsum h_le h_dom
    _ = ((∑' m : ℕ, ‖c (m + K)‖ * r ^ (m + K)) / r ^ K) * ‖h‖ ^ K := by
        rw [tsum_mul_right]
        ring

lemma pow_one_add_sub_one_le (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) ^ k - 1‖ ≤ (k : ℝ) * 2 ^ k * ‖z‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1z : ‖1 + z‖ ≤ 2 := by
      calc
        ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ = 1 + ‖z‖ := by simp
        _ ≤ 2 := by linarith
    have h_id : (1 + z) ^ (m + 1) - 1 = (1 + z) * ((1 + z) ^ m - 1) + z := by ring
    rw [h_id]
    calc
      ‖(1 + z) * ((1 + z) ^ m - 1) + z‖
        ≤ ‖(1 + z) * ((1 + z) ^ m - 1)‖ + ‖z‖ := norm_add_le _ _
      _ = ‖1 + z‖ * ‖(1 + z) ^ m - 1‖ + ‖z‖ := by rw [norm_mul]
      _ ≤ 2 * ((m : ℝ) * 2 ^ m * ‖z‖) + ‖z‖ := by
          gcongr
      _ = (2 * (m : ℝ) * 2 ^ m + 1) * ‖z‖ := by ring
      _ ≤ (((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1)) * ‖z‖ := by
          gcongr
          push_cast
          have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          nlinarith [Nat.cast_nonneg (α := ℝ) m, h2m]

noncomputable def t_poly (u : ℂ) : ℂ :=
  (1 / 8 : ℂ) * u ^ 3 + (a_val ^ 4 / 7) * u ^ 4

noncomputable def w₀ (u : ℂ) : ℂ :=
  a_val * u * (1 + t_poly u)

noncomputable def P_poly (u : ℂ) : ℂ :=
  a_val * u + (a_val / 8) * u ^ 4 - (3 / 28 : ℂ) * a_val ^ 5 * u ^ 5

noncomputable def R_cusp (u : ℂ) : ℂ :=
  C_cusp u - P_poly u

lemma analyticAt_P_poly : AnalyticAt ℂ P_poly 0 := by
  have h1 : AnalyticAt ℂ (fun u : ℂ => a_val * u) 0 := analyticAt_const.mul analyticAt_id
  have h2 : AnalyticAt ℂ (fun u : ℂ => (a_val / 8) * u ^ 4) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 4)
  have h3 : AnalyticAt ℂ (fun u : ℂ => (3 / 28 : ℂ) * a_val ^ 5 * u ^ 5) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 5)
  exact (h1.add h2).sub h3

lemma analyticAt_R_cusp : AnalyticAt ℂ R_cusp 0 :=
  analyticAt_C_cusp.sub analyticAt_P_poly

lemma t_poly_bound {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖t_poly u‖ ≤ ((1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 3 := by
  unfold t_poly
  have h1 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
  have h2 : ‖a_val ^ 4 / 7‖ = ‖a_val‖ ^ 4 / 7 := by
    rw [norm_div, norm_pow, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  calc
    ‖(1 / 8 : ℂ) * u ^ 3 + (a_val ^ 4 / 7) * u ^ 4‖
      ≤ ‖(1 / 8 : ℂ) * u ^ 3‖ + ‖(a_val ^ 4 / 7) * u ^ 4‖ := norm_add_le _ _
    _ = (1 / 8 : ℝ) * ‖u‖ ^ 3 + (‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 4 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, h1, h2]
    _ ≤ (1 / 8 : ℝ) * ‖u‖ ^ 3 + (‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 3 := by
        have hu43 : ‖u‖ ^ 4 ≤ ‖u‖ ^ 3 := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg u) 3) hu
        gcongr
    _ = ((1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 3 := by ring

lemma G_c_trunc_bound {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖3 * G_c w - (w ^ 3 - (3 / 7 : ℂ) * w ^ 7)‖ ≤ 2 * ‖w‖ ^ 11 := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have hs := summable_G_c hw1
  have h_split := hs.tsum_eq_zero_add
  have hs1 : Summable (fun m : ℕ => ((-1 : ℂ) ^ (m + 1) / (4 * ((m + 1 : ℕ) : ℂ) + 3)) * w ^ (4 * (m + 1) + 3)) :=
    (summable_nat_add_iff 1).2 hs
  have h_split2 := hs1.tsum_eq_zero_add
  have h_tail_eq : G_c w = (1 / 3 : ℂ) * w ^ 3 - (1 / 7 : ℂ) * w ^ 7 +
      ∑' m : ℕ, ((-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) := by
    unfold G_c
    rw [h_split, h_split2]
    have h0 : ((-1 : ℂ) ^ 0 / (4 * ((0 : ℕ) : ℂ) + 3)) * w ^ (4 * 0 + 3) = (1 / 3 : ℂ) * w ^ 3 := by
      norm_num
    have h1 : ((-1 : ℂ) ^ (0 + 1) / (4 * ((0 + 1 : ℕ) : ℂ) + 3)) * w ^ (4 * (0 + 1) + 3) =
        -(1 / 7 : ℂ) * w ^ 7 := by
      norm_num
    rw [h0, h1]
    have ht : (∑' b : ℕ, ((-1 : ℂ) ^ (b + 1 + 1) / (4 * ((b + 1 + 1 : ℕ) : ℂ) + 3)) * w ^ (4 * (b + 1 + 1) + 3)) =
        ∑' m : ℕ, ((-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) := by
      refine tsum_congr fun m => ?_
      rw [show 4 * (m + 1 + 1) + 3 = 4 * m + 11 by omega]
    rw [ht]
    ring
  rw [h_tail_eq]
  have hsub : 3 * ((1 / 3 : ℂ) * w ^ 3 - (1 / 7 : ℂ) * w ^ 7 +
      ∑' m : ℕ, ((-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)) -
      (w ^ 3 - (3 / 7 : ℂ) * w ^ 7) =
      ∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) := by
    rw [mul_add, ← tsum_mul_left]
    have h3 : 3 * ((1 / 3 : ℂ) * w ^ 3 - (1 / 7 : ℂ) * w ^ 7) - (w ^ 3 - (3 / 7 : ℂ) * w ^ 7) = 0 := by ring
    have hts_mul : (∑' m : ℕ, 3 * (((-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11))) =
        ∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) :=
      tsum_congr fun m => by ring
    rw [hts_mul]
    calc
      3 * ((1 / 3 : ℂ) * w ^ 3 - (1 / 7 : ℂ) * w ^ 7) +
          (∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)) -
          (w ^ 3 - (3 / 7 : ℂ) * w ^ 7)
        = (3 * ((1 / 3 : ℂ) * w ^ 3 - (1 / 7 : ℂ) * w ^ 7) - (w ^ 3 - (3 / 7 : ℂ) * w ^ 7)) +
          ∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) := by ring
      _ = ∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11) := by
            rw [h3, zero_add]
  rw [hsub]
  have hg : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m * ‖w‖ ^ 11) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _
  have hle : ∀ m : ℕ, ‖(3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)‖ ≤
      (1 / 2 : ℝ) ^ m * ‖w‖ ^ 11 := fun m => by
    have hden_m : ‖4 * ((m + 2 : ℕ) : ℂ) + 3‖ = 4 * ((m : ℝ) + 2) + 3 := by
      rw [show 4 * ((m + 2 : ℕ) : ℂ) + 3 = ((4 * ((m : ℝ) + 2) + 3 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      hden_m, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num), norm_pow, pow_add, pow_mul, ← mul_assoc]
    have hcoeff : (3 : ℝ) / (4 * ((m : ℝ) + 2) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hw4 : (‖w‖ ^ 4) ^ m ≤ (1 / 2 : ℝ) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      calc
        ‖w‖ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg w) hw 4
        _ ≤ 1 / 2 := by norm_num
    calc
      (3 : ℝ) / (4 * ((m : ℝ) + 2) + 3) * (‖w‖ ^ 4) ^ m * ‖w‖ ^ 11
        ≤ 1 * (1 / 2 : ℝ) ^ m * ‖w‖ ^ 11 := by gcongr
      _ = (1 / 2 : ℝ) ^ m * ‖w‖ ^ 11 := by ring
  have hns : Summable (fun m : ℕ =>
      ‖(3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    ‖∑' m : ℕ, (3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)‖
      ≤ ∑' m : ℕ, ‖(3 * (-1 : ℂ) ^ (m + 2) / (4 * ((m + 2 : ℕ) : ℂ) + 3)) * w ^ (4 * m + 11)‖ :=
        norm_tsum_le_tsum_norm hns
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * ‖w‖ ^ 11 := hns.tsum_le_tsum hle hg
    _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * ‖w‖ ^ 11 := tsum_mul_right
    _ = 2 * ‖w‖ ^ 11 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma hb2_bound_aux :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u : ℂ, ‖u‖ ≤ 1 / 2 →
      ‖3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) -
        ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6)‖ ≤ C₂ * ‖u‖ ^ 9 := by
  have ht_sum1 : Summable (fun k : ℕ => ‖(bin_real (1 / 4) k : ℂ)‖ * (1 / 2 : ℝ) ^ k) := by
    have hs := (one_sub_cpow_hasSum (s := 1 / 4) (h := (1 / 2 : ℂ)) (by norm_num)).summable.norm
    refine hs.congr fun k => ?_
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  let S₁ : ℝ := ∑' m : ℕ, ‖(bin_real (1 / 4) (m + 3) : ℂ)‖ * (1 / 2 : ℝ) ^ (m + 3)
  have hS₁ : 0 ≤ S₁ := tsum_nonneg fun m => by positivity
  refine ⟨3 * R_val * (S₁ / (1 / 2 : ℝ) ^ 3), by have := R_pos; positivity, fun u hu_half => ?_⟩
  have hu3 : ‖u ^ 3‖ ≤ 1 / 2 := by
    rw [norm_pow]
    calc
      ‖u‖ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg u) hu_half 3
      _ ≤ 1 / 2 := by norm_num
  have hu3_lt : ‖u ^ 3‖ < 1 := lt_of_le_of_lt hu3 (by norm_num)
  have hsum := one_sub_cpow_hasSum (s := 1 / 4) hu3_lt
  have hs1 := hsum.summable
  have hs2 := (summable_nat_add_iff 1).2 hs1
  have hs3 := (summable_nat_add_iff 1).2 hs2
  have h_tsum_split : (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ) =
      1 - (1 / 4 : ℂ) * u ^ 3 - (3 / 32 : ℂ) * u ^ 6 +
        ∑' m : ℕ, (bin_real (1 / 4) (m + 3) : ℂ) * (u ^ 3) ^ (m + 3) := by
    rw [← hsum.tsum_eq, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add, hs3.tsum_eq_zero_add]
    have hb0 : (bin_real (1 / 4) 0 : ℂ) * (u ^ 3) ^ 0 = 1 := by simp [bin_real_zero]
    have hb1 : (bin_real (1 / 4) (0 + 1) : ℂ) * (u ^ 3) ^ (0 + 1) = -(1 / 4 : ℂ) * u ^ 3 := by
      simp [bin_real_one]
    have hb2 : (bin_real (1 / 4) (0 + 1 + 1) : ℂ) * (u ^ 3) ^ (0 + 1 + 1) = -(3 / 32 : ℂ) * u ^ 6 := by
      rw [show (0 + 1 + 1 : ℕ) = 2 by decide, bin_real_two]
      push_cast
      ring
    have hts : (∑' b : ℕ, (bin_real (1 / 4) (b + 1 + 1 + 1) : ℂ) * (u ^ 3) ^ (b + 1 + 1 + 1)) =
        ∑' m : ℕ, (bin_real (1 / 4) (m + 3) : ℂ) * (u ^ 3) ^ (m + 3) :=
      tsum_congr fun m => rfl
    rw [hb0, hb1, hb2, hts]
    ring
  have hdiff : 3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) -
      ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6) =
      -(3 * (R_val : ℂ)) * ∑' m : ℕ, (bin_real (1 / 4) (m + 3) : ℂ) * (u ^ 3) ^ (m + 3) := by
    rw [h_tsum_split]
    have hd : (d_val : ℂ) = 3 * (R_val : ℂ) / 4 := by unfold d_val; push_cast; ring
    rw [hd]
    ring
  rw [hdiff, norm_mul, norm_neg, norm_mul,
    show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num), Complex.norm_real, Real.norm_of_nonneg R_pos.le]
  have htail := (norm_tsum_tail_le (c := fun k => (bin_real (1 / 4) k : ℂ))
    (by norm_num : (0 : ℝ) < 1 / 2) 3 ht_sum1 hu3).2
  have hpow9 : ‖u ^ 3‖ ^ 3 = ‖u‖ ^ 9 := by rw [norm_pow, ← pow_mul]
  rw [hpow9] at htail
  calc
    3 * R_val * ‖∑' m : ℕ, (bin_real (1 / 4) (m + 3) : ℂ) * (u ^ 3) ^ (m + 3)‖
      ≤ 3 * R_val * ((S₁ / (1 / 2 : ℝ) ^ 3) * ‖u‖ ^ 9) :=
        mul_le_mul_of_nonneg_left htail (by have := R_pos; positivity)
    _ = 3 * R_val * (S₁ / (1 / 2 : ℝ) ^ 3) * ‖u‖ ^ 9 := by ring

private lemma w_cusp_sub_w0_O7 :
    ∃ C_w : ℝ, 0 ≤ C_w ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : ℂ, ‖u‖ < ρ →
      ‖w_cusp u - w₀ u‖ ≤ C_w * ‖u‖ ^ 7 ∧
      ‖w_cusp u‖ ≤ (5 / 4 : ℝ) * ‖a_val‖ * ‖u‖ ∧
      ‖w_cusp u ^ 4‖ ≤ 1 / 2 ∧
      ‖u‖ ≤ 1 / 2 ∧
      ‖t_poly u‖ ≤ ((1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 3 ∧
      ‖t_poly u‖ ≤ 1 / 4 := by
  obtain ⟨C₂, hC₂_nonneg, hC₂⟩ := hb2_bound_aux
  have hev_deriv : ∀ᶠ u in 𝓝 (0 : ℂ), ‖w_cusp u - a_val * u‖ ≤ (‖a_val‖ / 4) * ‖u‖ := by
    have hlo := hasDerivAt_w_cusp_zero.hasFDerivAt.isLittleO
    have h0 : 0 < ‖a_val‖ / 4 := div_pos (norm_pos_iff.2 a_val_ne_zero) (by norm_num)
    filter_upwards [hlo.bound h0] with u hu
    simpa [w_cusp_zero, mul_comm a_val u] using hu
  have hev_norm_w : ∀ᶠ u in 𝓝 (0 : ℂ), ‖w_cusp u‖ ≤ 1 / 2 := by
    have hcont : ContinuousAt w_cusp 0 := analyticAt_w_cusp.continuousAt
    exact hcont.eventually (by
      have hb := Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [w_cusp_zero]
      exact Filter.mem_of_superset hb fun w hw => (by simpa using hw : ‖w‖ < 1 / 2).le)
  have hev_u_small : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ ≤ 1 / 2 ∧
      ((1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7) * ‖u‖ ^ 3 ≤ 1 / 4 := by
    let B_t : ℝ := (1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7
    have hB : 0 < B_t := by positivity
    let r_u : ℝ := min (1 / 2) ((1 / (4 * B_t)) ^ ((1 : ℝ) / 3))
    have hru : 0 < r_u := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hball : Metric.ball (0 : ℂ) r_u ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hru
    refine Filter.mem_of_superset hball fun u hu => ?_
    have hu_lt : ‖u‖ < r_u := by simpa using hu
    refine ⟨(hu_lt.le).trans (min_le_left _ _), ?_⟩
    have hu3 : ‖u‖ ^ 3 ≤ 1 / (4 * B_t) := by
      have h1 : ‖u‖ ≤ (1 / (4 * B_t)) ^ ((1 : ℝ) / 3) := hu_lt.le.trans (min_le_right _ _)
      calc
        ‖u‖ ^ 3 ≤ ((1 / (4 * B_t)) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (norm_nonneg u) h1 3
        _ = 1 / (4 * B_t) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    calc
      B_t * ‖u‖ ^ 3 ≤ B_t * (1 / (4 * B_t)) := by gcongr
      _ = 1 / 4 := by field_simp [hB.ne']
  have hev_Gc := G_c_w_cusp_near_zero
  have hev_slit : ∀ᶠ u in 𝓝 (0 : ℂ), ‖w_cusp u ^ 4‖ ≤ 1 / 2 := by
    filter_upwards [hev_norm_w] with u hu
    rw [norm_pow]
    calc
      ‖w_cusp u‖ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
      _ ≤ 1 / 2 := by norm_num
  have hev_Mw : ∀ᶠ u in 𝓝 (0 : ℂ), (5 / 4 : ℝ) * ‖a_val‖ * ‖u‖ ≤ 1 / 2 := by
    have ha_pos : 0 < ‖a_val‖ := norm_pos_iff.2 a_val_ne_zero
    have hMw : 0 < (5 / 4 : ℝ) * ‖a_val‖ := by positivity
    have hb := Metric.ball_mem_nhds (0 : ℂ) (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hMw)
    refine Filter.mem_of_superset hb fun u hu => ?_
    have hu' : ‖u‖ < (1 / 2) / ((5 / 4 : ℝ) * ‖a_val‖) := by simpa using hu
    calc
      (5 / 4 : ℝ) * ‖a_val‖ * ‖u‖ ≤ (5 / 4 : ℝ) * ‖a_val‖ * ((1 / 2) / ((5 / 4 : ℝ) * ‖a_val‖)) := by gcongr
      _ = 1 / 2 := mul_div_cancel₀ _ hMw.ne'
  have hev_all := hev_deriv.and (hev_norm_w.and (hev_u_small.and (hev_Gc.and (hev_slit.and hev_Mw))))
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.1 hev_all
  let B_t : ℝ := (1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7
  let C₁ : ℝ := 2 * ((5 / 4 : ℝ) * ‖a_val‖) ^ 11
  let C₃ : ℝ := ‖a_val‖ ^ 3 * (3 * B_t ^ 2 + B_t ^ 3) + (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t)
  let C_num : ℝ := C₁ + C₂ + C₃
  let C_w : ℝ := 2 * C_num / ‖a_val‖ ^ 2
  let M_w : ℝ := (5 / 4 : ℝ) * ‖a_val‖
  refine ⟨C_w, by positivity, ρ, hρ_pos, fun u hu => ?_⟩
  obtain ⟨h_du, h_wnorm, ⟨hu_half, hu_Bt⟩, h_Gc_u, h_w4, h_Mw_u⟩ := hρ_ball u (by simpa using hu)
  have hu1 : ‖u‖ ≤ 1 := hu_half.trans (by norm_num)
  have h_tp : ‖t_poly u‖ ≤ B_t * ‖u‖ ^ 3 := t_poly_bound hu1
  have h_tp1 : ‖t_poly u‖ ≤ 1 / 4 := h_tp.trans hu_Bt
  have h_tp_le1 : ‖t_poly u‖ ≤ 1 := h_tp1.trans (by norm_num)
  have hw_le_Mw : ‖w_cusp u‖ ≤ M_w * ‖u‖ := by
    calc
      ‖w_cusp u‖ = ‖a_val * u + (w_cusp u - a_val * u)‖ := by ring_nf
      _ ≤ ‖a_val * u‖ + ‖w_cusp u - a_val * u‖ := norm_add_le _ _
      _ ≤ ‖a_val‖ * ‖u‖ + (‖a_val‖ / 4) * ‖u‖ := by rw [norm_mul]; gcongr
      _ = M_w * ‖u‖ := by dsimp [M_w]; ring
  have hw0_le_Mw : ‖w₀ u‖ ≤ M_w * ‖u‖ := by
    unfold w₀
    have h1t : ‖1 + t_poly u‖ ≤ 5 / 4 := by
      calc
        ‖1 + t_poly u‖ ≤ ‖(1 : ℂ)‖ + ‖t_poly u‖ := norm_add_le _ _
        _ = 1 + ‖t_poly u‖ := by simp
        _ ≤ 5 / 4 := by linarith
    calc
      ‖a_val * u * (1 + t_poly u)‖ = ‖a_val‖ * ‖u‖ * ‖1 + t_poly u‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a_val‖ * ‖u‖ * (5 / 4) := by gcongr
      _ = M_w * ‖u‖ := by dsimp [M_w]; ring
  have hw0_sub : ‖w₀ u - a_val * u‖ ≤ (‖a_val‖ / 4) * ‖u‖ := by
    have heq : w₀ u - a_val * u = a_val * u * t_poly u := by unfold w₀; ring
    rw [heq, norm_mul, norm_mul]
    calc
      ‖a_val‖ * ‖u‖ * ‖t_poly u‖ ≤ ‖a_val‖ * ‖u‖ * (1 / 4) := by gcongr
      _ = (‖a_val‖ / 4) * ‖u‖ := by ring
  have hb₁ : ‖3 * G_c (w_cusp u) - (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7)‖ ≤ C₁ * ‖u‖ ^ 9 := by
    have hb := G_c_trunc_bound h_wnorm
    have hpow11 : ‖w_cusp u‖ ^ 11 ≤ M_w ^ 11 * ‖u‖ ^ 11 := by
      calc
        ‖w_cusp u‖ ^ 11 ≤ (M_w * ‖u‖) ^ 11 := pow_le_pow_left₀ (norm_nonneg _) hw_le_Mw 11
        _ = M_w ^ 11 * ‖u‖ ^ 11 := mul_pow _ _ _
    have hu11 : ‖u‖ ^ 11 ≤ ‖u‖ ^ 9 := by
      calc
        ‖u‖ ^ 11 = ‖u‖ ^ 9 * ‖u‖ ^ 2 := by ring
        _ ≤ ‖u‖ ^ 9 * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
        _ = ‖u‖ ^ 9 := mul_one _
    calc
      ‖3 * G_c (w_cusp u) - (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7)‖
        ≤ 2 * ‖w_cusp u‖ ^ 11 := hb
      _ ≤ 2 * (M_w ^ 11 * ‖u‖ ^ 11) := by gcongr
      _ ≤ 2 * (M_w ^ 11 * ‖u‖ ^ 9) := by gcongr
      _ = C₁ * ‖u‖ ^ 9 := by dsimp [C₁, M_w]; ring
  have hb₂ := hC₂ u hu_half
  have hb₃ : ‖(w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) -
      ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6)‖ ≤ C₃ * ‖u‖ ^ 9 := by
    have h_alg : (w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) -
        ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6) =
        a_val ^ 3 * u ^ 3 * (3 * t_poly u ^ 2 + t_poly u ^ 3) -
          (3 / 7 : ℂ) * (a_val * u) ^ 7 * ((1 + t_poly u) ^ 7 - 1) := by
      have ha3 : (d_val : ℂ) = a_val ^ 3 := a_val_cube.symm
      unfold w₀
      rw [ha3]
      have h_lin : a_val ^ 3 * u ^ 3 * (1 + 3 * t_poly u) - (3 / 7 : ℂ) * (a_val * u) ^ 7 -
          (a_val ^ 3 * u ^ 3 + (3 / 8 : ℂ) * a_val ^ 3 * u ^ 6) = 0 := by
        unfold t_poly
        ring
      linear_combination h_lin
    rw [h_alg]
    have h_p1 : ‖a_val ^ 3 * u ^ 3 * (3 * t_poly u ^ 2 + t_poly u ^ 3)‖ ≤
        ‖a_val‖ ^ 3 * (3 * B_t ^ 2 + B_t ^ 3) * ‖u‖ ^ 9 := by
      have htp2 : ‖t_poly u‖ ^ 2 ≤ B_t ^ 2 * ‖u‖ ^ 6 := by
        calc
          ‖t_poly u‖ ^ 2 ≤ (B_t * ‖u‖ ^ 3) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_tp 2
          _ = B_t ^ 2 * ‖u‖ ^ 6 := by ring
      have htp3' : ‖t_poly u‖ ^ 3 ≤ B_t ^ 3 * ‖u‖ ^ 6 := by
        calc
          ‖t_poly u‖ ^ 3 ≤ (B_t * ‖u‖ ^ 3) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h_tp 3
          _ = B_t ^ 3 * ‖u‖ ^ 6 * ‖u‖ ^ 3 := by ring
          _ ≤ B_t ^ 3 * ‖u‖ ^ 6 * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
          _ = B_t ^ 3 * ‖u‖ ^ 6 := mul_one _
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      calc
        ‖a_val‖ ^ 3 * ‖u‖ ^ 3 * ‖3 * t_poly u ^ 2 + t_poly u ^ 3‖
          ≤ ‖a_val‖ ^ 3 * ‖u‖ ^ 3 * (3 * ‖t_poly u‖ ^ 2 + ‖t_poly u‖ ^ 3) := by
            gcongr
            calc
              ‖3 * t_poly u ^ 2 + t_poly u ^ 3‖ ≤ ‖3 * t_poly u ^ 2‖ + ‖t_poly u ^ 3‖ := norm_add_le _ _
              _ = 3 * ‖t_poly u‖ ^ 2 + ‖t_poly u‖ ^ 3 := by
                rw [norm_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
                  Real.norm_of_nonneg (by norm_num), norm_pow, norm_pow]
        _ ≤ ‖a_val‖ ^ 3 * ‖u‖ ^ 3 * (3 * (B_t ^ 2 * ‖u‖ ^ 6) + B_t ^ 3 * ‖u‖ ^ 6) := by gcongr
        _ = ‖a_val‖ ^ 3 * (3 * B_t ^ 2 + B_t ^ 3) * ‖u‖ ^ 9 := by ring
    have h_p2 : ‖(3 / 7 : ℂ) * (a_val * u) ^ 7 * ((1 + t_poly u) ^ 7 - 1)‖ ≤
        (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t) * ‖u‖ ^ 9 := by
      have h7 := pow_one_add_sub_one_le 7 h_tp_le1
      push_cast at h7
      have h7' : ‖(1 + t_poly u) ^ 7 - 1‖ ≤ (7 : ℝ) * 2 ^ 7 * (B_t * ‖u‖ ^ 3) :=
        h7.trans (by gcongr)
      have h37 : ‖(3 / 7 : ℂ)‖ = 3 / 7 := by norm_num
      rw [norm_mul, norm_mul, h37, norm_pow, norm_mul]
      calc
        (3 / 7 : ℝ) * (‖a_val‖ * ‖u‖) ^ 7 * ‖(1 + t_poly u) ^ 7 - 1‖
          ≤ (3 / 7 : ℝ) * (‖a_val‖ * ‖u‖) ^ 7 * ((7 : ℝ) * 2 ^ 7 * (B_t * ‖u‖ ^ 3)) := by gcongr
        _ = (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t) * (‖u‖ ^ 9 * ‖u‖) := by ring
        _ ≤ (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t) * (‖u‖ ^ 9 * 1) := by gcongr
        _ = (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t) * ‖u‖ ^ 9 := by rw [mul_one]
    calc
      ‖a_val ^ 3 * u ^ 3 * (3 * t_poly u ^ 2 + t_poly u ^ 3) -
          (3 / 7 : ℂ) * (a_val * u) ^ 7 * ((1 + t_poly u) ^ 7 - 1)‖
        ≤ ‖a_val ^ 3 * u ^ 3 * (3 * t_poly u ^ 2 + t_poly u ^ 3)‖ +
            ‖(3 / 7 : ℂ) * (a_val * u) ^ 7 * ((1 + t_poly u) ^ 7 - 1)‖ := norm_sub_le _ _
      _ ≤ ‖a_val‖ ^ 3 * (3 * B_t ^ 2 + B_t ^ 3) * ‖u‖ ^ 9 +
            (3 / 7 : ℝ) * ‖a_val‖ ^ 7 * (7 * 2 ^ 7 * B_t) * ‖u‖ ^ 9 := add_le_add h_p1 h_p2
      _ = C₃ * ‖u‖ ^ 9 := by dsimp [C₃]; ring
  let K : ℂ := w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 -
    (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)
  have hK_id : (w_cusp u - w₀ u) * K =
      (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7) - (w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) := by
    dsimp [K]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    ring
  have hK_bound : ‖(w_cusp u - w₀ u) * K‖ ≤ C_num * ‖u‖ ^ 9 := by
    rw [hK_id]
    have h_split : (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7) - (w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) =
        -(3 * G_c (w_cusp u) - (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7)) +
          (3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) -
            ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6)) -
          ((w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) -
            ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6)) := by
      rw [← h_Gc_u]
      ring
    rw [h_split]
    have hn1 := norm_sub_le
      (-(3 * G_c (w_cusp u) - (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7)) +
        (3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) -
          ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6)))
      ((w₀ u ^ 3 - (3 / 7 : ℂ) * w₀ u ^ 7) -
        ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6))
    have hn2 := norm_add_le
      (-(3 * G_c (w_cusp u) - (w_cusp u ^ 3 - (3 / 7 : ℂ) * w_cusp u ^ 7)))
      (3 * (R_val : ℂ) * (1 - (1 - u ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) -
        ((d_val : ℂ) * u ^ 3 + (3 / 8 : ℂ) * (d_val : ℂ) * u ^ 6))
    rw [norm_neg] at hn2
    calc
      ‖_‖ ≤ C₁ * ‖u‖ ^ 9 + C₂ * ‖u‖ ^ 9 + C₃ * ‖u‖ ^ 9 := by linarith
      _ = C_num * ‖u‖ ^ 9 := by dsimp [C_num]; ring
  have hK_low : (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 ≤ ‖K‖ := by
    have h_sum3 : ‖w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2‖ ≤
        (27 / 16 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by
      have hid : w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2 =
          (w_cusp u - a_val * u) * (w_cusp u + a_val * u) +
            ((w_cusp u - a_val * u) * w₀ u + a_val * u * (w₀ u - a_val * u)) +
            (w₀ u - a_val * u) * (w₀ u + a_val * u) := by ring
      rw [hid]
      have hw_add : ‖w_cusp u + a_val * u‖ ≤ (9 / 4 : ℝ) * ‖a_val‖ * ‖u‖ := by
        calc
          ‖w_cusp u + a_val * u‖ ≤ ‖w_cusp u‖ + ‖a_val * u‖ := norm_add_le _ _
          _ ≤ M_w * ‖u‖ + ‖a_val‖ * ‖u‖ := by rw [norm_mul]; gcongr
          _ = (9 / 4 : ℝ) * ‖a_val‖ * ‖u‖ := by dsimp [M_w]; ring
      have hw0_add : ‖w₀ u + a_val * u‖ ≤ (9 / 4 : ℝ) * ‖a_val‖ * ‖u‖ := by
        calc
          ‖w₀ u + a_val * u‖ ≤ ‖w₀ u‖ + ‖a_val * u‖ := norm_add_le _ _
          _ ≤ M_w * ‖u‖ + ‖a_val‖ * ‖u‖ := by rw [norm_mul]; gcongr
          _ = (9 / 4 : ℝ) * ‖a_val‖ * ‖u‖ := by dsimp [M_w]; ring
      have hn1 := norm_add_le ((w_cusp u - a_val * u) * (w_cusp u + a_val * u))
        ((w_cusp u - a_val * u) * w₀ u + a_val * u * (w₀ u - a_val * u))
      have hn2 := norm_add_le ((w_cusp u - a_val * u) * (w_cusp u + a_val * u) +
        ((w_cusp u - a_val * u) * w₀ u + a_val * u * (w₀ u - a_val * u)))
        ((w₀ u - a_val * u) * (w₀ u + a_val * u))
      have hn3 := norm_add_le ((w_cusp u - a_val * u) * w₀ u) (a_val * u * (w₀ u - a_val * u))
      simp only [norm_mul] at hn1 hn2 hn3
      calc
        ‖_‖ ≤ ‖w_cusp u - a_val * u‖ * ‖w_cusp u + a_val * u‖ +
            (‖w_cusp u - a_val * u‖ * ‖w₀ u‖ + ‖a_val‖ * ‖u‖ * ‖w₀ u - a_val * u‖) +
            ‖w₀ u - a_val * u‖ * ‖w₀ u + a_val * u‖ := by linarith
        _ ≤ ((‖a_val‖ / 4) * ‖u‖) * ((9 / 4 : ℝ) * ‖a_val‖ * ‖u‖) +
              (((‖a_val‖ / 4) * ‖u‖) * (M_w * ‖u‖) + ‖a_val‖ * ‖u‖ * ((‖a_val‖ / 4) * ‖u‖)) +
              ((‖a_val‖ / 4) * ‖u‖) * ((9 / 4 : ℝ) * ‖a_val‖ * ‖u‖) := by gcongr
        _ = (27 / 16 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by dsimp [M_w]; ring
    have h_sum7 : ‖(3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖ ≤
        (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by
      have h37 : ‖(3 / 7 : ℂ)‖ = 3 / 7 := by norm_num
      rw [norm_mul, h37]
      have hterm : ∀ j ∈ Finset.range 7, ‖w_cusp u ^ j * w₀ u ^ (6 - j)‖ ≤ (M_w * ‖u‖) ^ 6 := fun j hj => by
        have hj' : j ≤ 6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc
          ‖w_cusp u‖ ^ j * ‖w₀ u‖ ^ (6 - j)
            ≤ (M_w * ‖u‖) ^ j * (M_w * ‖u‖) ^ (6 - j) := by gcongr
          _ = (M_w * ‖u‖) ^ (j + (6 - j)) := (pow_add _ _ _).symm
          _ = (M_w * ‖u‖) ^ 6 := by rw [Nat.add_sub_cancel' hj']
      have hsum_le : ‖∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖ ≤ 7 * (M_w * ‖u‖) ^ 6 := by
        calc
          ‖∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖
            ≤ ∑ j ∈ Finset.range 7, ‖w_cusp u ^ j * w₀ u ^ (6 - j)‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ Finset.range 7, (M_w * ‖u‖) ^ 6 := Finset.sum_le_sum hterm
          _ = 7 * (M_w * ‖u‖) ^ 6 := by simp
      have h6_le : 3 * (M_w * ‖u‖) ^ 6 ≤ (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by
        have h4 : (M_w * ‖u‖) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h_Mw_u 4
        calc
          3 * (M_w * ‖u‖) ^ 6 = 3 * (M_w * ‖u‖) ^ 4 * (M_w ^ 2 * ‖u‖ ^ 2) := by ring
          _ ≤ 3 * (1 / 2 : ℝ) ^ 4 * (M_w ^ 2 * ‖u‖ ^ 2) := by gcongr
          _ = (75 / 256 : ℝ) * (‖a_val‖ ^ 2 * ‖u‖ ^ 2) := by dsimp [M_w]; ring
          _ ≤ (1 / 2 : ℝ) * (‖a_val‖ ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by ring
      linarith
    have hK_eq : K = 3 * (a_val * u) ^ 2 +
        ((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
          (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)) := by
      dsimp [K]; ring
    rw [hK_eq]
    have hrev : 3 * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 -
        ‖(w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
          (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖ ≤
        ‖3 * (a_val * u) ^ 2 +
          ((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
            (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j))‖ := by
      have h3au : ‖3 * (a_val * u) ^ 2‖ = 3 * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_mul, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num), norm_pow, norm_mul]
        ring
      have h_tri := norm_add_le
        (3 * (a_val * u) ^ 2 +
          ((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
            (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)))
        (-((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
          (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)))
      have h_id : (3 * (a_val * u) ^ 2 +
          ((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
            (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j))) +
          (-((w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
            (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j))) =
          3 * (a_val * u) ^ 2 := by ring
      rw [h_id, norm_neg, h3au] at h_tri
      linarith
    have hdiff_le : ‖(w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2) -
          (3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖ ≤
        (27 / 16 + 1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by
      calc
        ‖_‖ ≤ ‖w_cusp u ^ 2 + w_cusp u * w₀ u + w₀ u ^ 2 - 3 * (a_val * u) ^ 2‖ +
            ‖(3 / 7 : ℂ) * ∑ j ∈ Finset.range 7, w_cusp u ^ j * w₀ u ^ (6 - j)‖ := norm_sub_le _ _
        _ ≤ (27 / 16 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 :=
            add_le_add h_sum3 h_sum7
        _ = (27 / 16 + 1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by ring
    linarith [hrev, hdiff_le, mul_nonneg (sq_nonneg ‖a_val‖) (sq_nonneg ‖u‖)]
  refine ⟨?_, hw_le_Mw, h_w4, hu_half, h_tp, h_tp1⟩
  by_cases hu0 : u = 0
  · subst hu0
    have hw00 : w₀ 0 = 0 := by simp [w₀]
    simp [w_cusp_zero, hw00]
  · have ha_pos : 0 < ‖a_val‖ := norm_pos_iff.2 a_val_ne_zero
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hden_pos : 0 < (1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2 := by positivity
    have hmul : ‖w_cusp u - w₀ u‖ * ((1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2) ≤ C_num * ‖u‖ ^ 9 := by
      calc
        ‖w_cusp u - w₀ u‖ * ((1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2)
          ≤ ‖w_cusp u - w₀ u‖ * ‖K‖ := by gcongr
        _ = ‖(w_cusp u - w₀ u) * K‖ := (norm_mul _ _).symm
        _ ≤ C_num * ‖u‖ ^ 9 := hK_bound
    have hdiv : ‖w_cusp u - w₀ u‖ ≤ C_num * ‖u‖ ^ 9 / ((1 / 2 : ℝ) * ‖a_val‖ ^ 2 * ‖u‖ ^ 2) :=
      (le_div_iff₀ hden_pos).2 hmul
    refine hdiv.trans_eq ?_
    dsimp [C_w]
    have ha2 : ‖a_val‖ ≠ 0 := ha_pos.ne'
    have hu_ne : ‖u‖ ≠ 0 := hu_pos.ne'
    field_simp [ha2, hu_ne]

private lemma C_cusp_sub_w_trunc_O7 :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ u : ℂ,
      ‖w_cusp u‖ ≤ (5 / 4 : ℝ) * ‖a_val‖ * ‖u‖ →
      ‖w_cusp u ^ 4‖ ≤ 1 / 2 →
      ‖u‖ ≤ 1 →
      ‖C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5)‖ ≤ C₄ * ‖u‖ ^ 7 := by
  have ht_sum2 : Summable (fun k : ℕ => ‖(bin_real (-(1 / 4)) k : ℂ)‖ * (1 / 2 : ℝ) ^ k) := by
    have hs := (one_sub_cpow_hasSum (s := -(1 / 4)) (h := (1 / 2 : ℂ)) (by norm_num)).summable.norm
    refine hs.congr fun k => ?_
    rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  let S₂ : ℝ := ∑' m : ℕ, ‖(bin_real (-(1 / 4)) (m + 2) : ℂ)‖ * (1 / 2 : ℝ) ^ (m + 2)
  have hS₂ : 0 ≤ S₂ := tsum_nonneg fun m => by positivity
  let M_w : ℝ := (5 / 4 : ℝ) * ‖a_val‖
  refine ⟨M_w * (S₂ / (1 / 2 : ℝ) ^ 2) * M_w ^ 8, by positivity, fun u hw_le_Mw h_w4 hu1 => ?_⟩
  have h_nz : 1 + w_cusp u ^ 4 ≠ 0 := by
    intro h0
    have heq : w_cusp u ^ 4 = -1 := eq_neg_of_add_eq_zero_right h0
    have hn := congrArg norm heq
    rw [norm_neg, norm_one] at hn
    linarith [h_w4]
  have h_cpow : Complex.exp (-(1 / 4 : ℂ) * Complex.log (1 + w_cusp u ^ 4)) =
      (1 - (-w_cusp u ^ 4)) ^ ((-(1 / 4 : ℝ)) : ℂ) := by
    rw [sub_neg_eq_add, Complex.cpow_def_of_ne_zero h_nz, mul_comm]
    congr 1
    push_cast
    ring
  have hw4_lt : ‖-w_cusp u ^ 4‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt h_w4 (by norm_num)
  have hsum2 := one_sub_cpow_hasSum (s := -(1 / 4)) hw4_lt
  have hsum2' : HasSum (fun k : ℕ => (bin_real (-(1 / 4)) k : ℂ) * (-w_cusp u ^ 4) ^ k)
      ((1 - (-w_cusp u ^ 4)) ^ (-((1 / 4 : ℝ) : ℂ))) := by
    simpa [Complex.ofReal_neg] using hsum2
  have hs1 := hsum2'.summable
  have hs2 := (summable_nat_add_iff 1).2 hs1
  have h_split : (1 - (-w_cusp u ^ 4)) ^ (-((1 / 4 : ℝ) : ℂ)) -
      (1 - (1 / 4 : ℂ) * w_cusp u ^ 4) =
      ∑' m : ℕ, (bin_real (-(1 / 4)) (m + 2) : ℂ) * (-w_cusp u ^ 4) ^ (m + 2) := by
    rw [← hsum2'.tsum_eq, hs1.tsum_eq_zero_add, hs2.tsum_eq_zero_add]
    have hb0 : (bin_real (-(1 / 4)) 0 : ℂ) * (-w_cusp u ^ 4) ^ 0 = 1 := by
      simp [bin_real_zero]
    have hb1 : (bin_real (-(1 / 4)) (0 + 1) : ℂ) * (-w_cusp u ^ 4) ^ (0 + 1) =
        -(1 / 4 : ℂ) * w_cusp u ^ 4 := by
      simp [bin_real_one]
    rw [hb0, hb1]
    have hts : (∑' b : ℕ, (bin_real (-(1 / 4)) (b + 1 + 1) : ℂ) * (-w_cusp u ^ 4) ^ (b + 1 + 1)) =
        ∑' m : ℕ, (bin_real (-(1 / 4)) (m + 2) : ℂ) * (-w_cusp u ^ 4) ^ (m + 2) :=
      tsum_congr fun _ => rfl
    rw [hts]
    ring
  have h_alg_c : C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) =
      w_cusp u * ((1 - (-w_cusp u ^ 4)) ^ ((-(1 / 4 : ℝ)) : ℂ) - (1 - (1 / 4 : ℂ) * w_cusp u ^ 4)) := by
    unfold C_cusp
    rw [h_cpow]
    ring
  rw [h_alg_c, h_split, norm_mul]
  have htail2 := (norm_tsum_tail_le (c := fun k => (bin_real (-(1 / 4)) k : ℂ))
    (by norm_num : (0 : ℝ) < 1 / 2) 2 ht_sum2 (by rw [norm_neg]; exact h_w4)).2
  have hnw : ‖-w_cusp u ^ 4‖ ^ 2 = ‖w_cusp u‖ ^ 8 := by
    rw [norm_neg, norm_pow, ← pow_mul]
  rw [hnw] at htail2
  have hpow8 : ‖w_cusp u‖ ^ 8 ≤ M_w ^ 8 * ‖u‖ ^ 8 := by
    calc
      ‖w_cusp u‖ ^ 8 ≤ (M_w * ‖u‖) ^ 8 := pow_le_pow_left₀ (norm_nonneg _) hw_le_Mw 8
      _ = M_w ^ 8 * ‖u‖ ^ 8 := mul_pow _ _ _
  have hu97 : ‖u‖ ^ 9 ≤ ‖u‖ ^ 7 := by
    calc
      ‖u‖ ^ 9 = ‖u‖ ^ 7 * ‖u‖ ^ 2 := by ring
      _ ≤ ‖u‖ ^ 7 * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
      _ = ‖u‖ ^ 7 := mul_one _
  calc
    ‖w_cusp u‖ * ‖∑' m : ℕ, (bin_real (-(1 / 4)) (m + 2) : ℂ) * (-w_cusp u ^ 4) ^ (m + 2)‖
      ≤ (M_w * ‖u‖) * ((S₂ / (1 / 2 : ℝ) ^ 2) * (M_w ^ 8 * ‖u‖ ^ 8)) := by
        gcongr
        exact htail2.trans (mul_le_mul_of_nonneg_left hpow8 (by positivity))
    _ = M_w * (S₂ / (1 / 2 : ℝ) ^ 2) * M_w ^ 8 * ‖u‖ ^ 9 := by ring
    _ ≤ M_w * (S₂ / (1 / 2 : ℝ) ^ 2) * M_w ^ 8 * ‖u‖ ^ 7 := by gcongr

lemma R_cusp_O7 : ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : ℂ, ‖u‖ < ρ → ‖R_cusp u‖ ≤ C * ‖u‖ ^ 7 := by
  obtain ⟨C_w, hCw_nonneg, ρ, hρ_pos, h_w_all⟩ := w_cusp_sub_w0_O7
  obtain ⟨C₄, hC₄_nonneg, h_C4⟩ := C_cusp_sub_w_trunc_O7
  let B_t : ℝ := (1 / 8 : ℝ) + ‖a_val‖ ^ 4 / 7
  let M_w : ℝ := (5 / 4 : ℝ) * ‖a_val‖
  let C₅ : ℝ := C_w * (1 + (1 / 4 : ℝ) * 5 * M_w ^ 4)
  let C₆ : ℝ := (1 / 4 : ℝ) * ‖a_val‖ ^ 5 * (5 * 2 ^ 5 * B_t)
  let C_tot : ℝ := C₄ + C₅ + C₆ + 1
  have hC₅_nonneg : 0 ≤ C₅ := by positivity
  have hC₆_nonneg : 0 ≤ C₆ := by positivity
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; linarith
  refine ⟨C_tot, hC_pos, ρ, hρ_pos, fun u hu => ?_⟩
  obtain ⟨hw_diff, hw_le_Mw, h_w4, hu_half, h_tp, h_tp1⟩ := h_w_all u hu
  have hu1 : ‖u‖ ≤ 1 := hu_half.trans (by norm_num)
  have h_tp_le1 : ‖t_poly u‖ ≤ 1 := h_tp1.trans (by norm_num)
  have hw0_le_Mw : ‖w₀ u‖ ≤ M_w * ‖u‖ := by
    unfold w₀
    have h1t : ‖1 + t_poly u‖ ≤ 5 / 4 := by
      calc
        ‖1 + t_poly u‖ ≤ ‖(1 : ℂ)‖ + ‖t_poly u‖ := norm_add_le _ _
        _ = 1 + ‖t_poly u‖ := by simp
        _ ≤ 5 / 4 := by linarith
    calc
      ‖a_val * u * (1 + t_poly u)‖ = ‖a_val‖ * ‖u‖ * ‖1 + t_poly u‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a_val‖ * ‖u‖ * (5 / 4) := by gcongr
      _ = M_w * ‖u‖ := by dsimp [M_w]; ring
  have hb₄ : ‖C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5)‖ ≤ C₄ * ‖u‖ ^ 7 :=
    h_C4 u hw_le_Mw h_w4 hu1
  have hb₅ : ‖(w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) - (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5)‖ ≤
      C₅ * ‖u‖ ^ 7 := by
    have h_alg5 : (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) - (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) =
        (w_cusp u - w₀ u) * (1 - (1 / 4 : ℂ) * ∑ j ∈ Finset.range 5, w_cusp u ^ j * w₀ u ^ (4 - j)) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      ring
    rw [h_alg5, norm_mul]
    have hterm5 : ∀ j ∈ Finset.range 5, ‖w_cusp u ^ j * w₀ u ^ (4 - j)‖ ≤ M_w ^ 4 := fun j hj => by
      have hj' : j ≤ 4 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul, norm_pow, norm_pow]
      calc
        ‖w_cusp u‖ ^ j * ‖w₀ u‖ ^ (4 - j)
          ≤ (M_w * ‖u‖) ^ j * (M_w * ‖u‖) ^ (4 - j) := by gcongr
        _ = (M_w * ‖u‖) ^ (j + (4 - j)) := (pow_add _ _ _).symm
        _ = M_w ^ 4 * ‖u‖ ^ 4 := by rw [Nat.add_sub_cancel' hj', mul_pow]
        _ ≤ M_w ^ 4 * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg u) hu1
        _ = M_w ^ 4 := mul_one _
    have hsum5 : ‖1 - (1 / 4 : ℂ) * ∑ j ∈ Finset.range 5, w_cusp u ^ j * w₀ u ^ (4 - j)‖ ≤
        1 + (1 / 4 : ℝ) * 5 * M_w ^ 4 := by
      have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      calc
        ‖1 - (1 / 4 : ℂ) * ∑ j ∈ Finset.range 5, w_cusp u ^ j * w₀ u ^ (4 - j)‖
          ≤ ‖(1 : ℂ)‖ + ‖(1 / 4 : ℂ) * ∑ j ∈ Finset.range 5, w_cusp u ^ j * w₀ u ^ (4 - j)‖ :=
            norm_sub_le _ _
        _ ≤ 1 + (1 / 4 : ℝ) * ∑ j ∈ Finset.range 5, ‖w_cusp u ^ j * w₀ u ^ (4 - j)‖ := by
            rw [norm_one, norm_mul, h14]; gcongr; exact norm_sum_le _ _
        _ ≤ 1 + (1 / 4 : ℝ) * ∑ _j ∈ Finset.range 5, M_w ^ 4 := by
            gcongr with j hj
            exact hterm5 j hj
        _ = 1 + (1 / 4 : ℝ) * 5 * M_w ^ 4 := by simp; ring
    calc
      ‖w_cusp u - w₀ u‖ * ‖1 - (1 / 4 : ℂ) * ∑ j ∈ Finset.range 5, w_cusp u ^ j * w₀ u ^ (4 - j)‖
        ≤ (C_w * ‖u‖ ^ 7) * (1 + (1 / 4 : ℝ) * 5 * M_w ^ 4) := by gcongr
      _ = C₅ * ‖u‖ ^ 7 := by dsimp [C₅]; ring
  have hb₆ : ‖(w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) - P_poly u‖ ≤ C₆ * ‖u‖ ^ 7 := by
    have h_alg6 : (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) - P_poly u =
        -(1 / 4 : ℂ) * (a_val * u) ^ 5 * ((1 + t_poly u) ^ 5 - 1) := by
      have hw0_pow : w₀ u ^ 5 = (a_val * u) ^ 5 * (1 + t_poly u) ^ 5 := by
        unfold w₀; ring
      have hlin : w₀ u - (1 / 4 : ℂ) * (a_val * u) ^ 5 - P_poly u = 0 := by
        unfold w₀ t_poly P_poly; ring
      rw [← sub_zero ((w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) - P_poly u), ← hlin]
      rw [hw0_pow]
      ring
    rw [h_alg6, norm_mul, norm_mul, norm_neg, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num,
      norm_pow, norm_mul]
    have h5 := pow_one_add_sub_one_le 5 h_tp_le1
    push_cast at h5
    have h5' : ‖(1 + t_poly u) ^ 5 - 1‖ ≤ (5 : ℝ) * 2 ^ 5 * (B_t * ‖u‖ ^ 3) :=
      h5.trans (by gcongr)
    have hu87 : ‖u‖ ^ 8 ≤ ‖u‖ ^ 7 := by
      calc
        ‖u‖ ^ 8 = ‖u‖ ^ 7 * ‖u‖ := by ring
        _ ≤ ‖u‖ ^ 7 * 1 := by gcongr
        _ = ‖u‖ ^ 7 := mul_one _
    calc
      (1 / 4 : ℝ) * (‖a_val‖ * ‖u‖) ^ 5 * ‖(1 + t_poly u) ^ 5 - 1‖
        ≤ (1 / 4 : ℝ) * (‖a_val‖ * ‖u‖) ^ 5 * ((5 : ℝ) * 2 ^ 5 * (B_t * ‖u‖ ^ 3)) := by gcongr
      _ = C₆ * ‖u‖ ^ 8 := by dsimp [C₆]; ring
      _ ≤ C₆ * ‖u‖ ^ 7 := by gcongr
  have hR_split : R_cusp u = (C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5)) +
      ((w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) - (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5)) +
      ((w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) - P_poly u) := by
    unfold R_cusp; ring
  rw [hR_split]
  have hn1 := norm_add_le ((C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5)) +
    ((w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) - (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5)))
    ((w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5) - P_poly u)
  have hn2 := norm_add_le (C_cusp u - (w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5))
    ((w_cusp u - (1 / 4 : ℂ) * w_cusp u ^ 5) - (w₀ u - (1 / 4 : ℂ) * w₀ u ^ 5))
  calc
    ‖_‖ ≤ C₄ * ‖u‖ ^ 7 + C₅ * ‖u‖ ^ 7 + C₆ * ‖u‖ ^ 7 := by linarith
    _ = (C₄ + C₅ + C₆) * ‖u‖ ^ 7 := by ring
    _ ≤ C_tot * ‖u‖ ^ 7 := by
        gcongr
        dsimp [C_tot]
        linarith

lemma R_cusp_factor_analytic :
    ∃ (δ₀ : ℝ) (A_cusp : ℂ → ℂ), 0 < δ₀ ∧
      AnalyticOnNhd ℂ A_cusp (Metric.ball 0 δ₀) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) δ₀, R_cusp u = u ^ 7 * A_cusp u := by
  obtain ⟨p_R, r_R, hp_R⟩ := analyticAt_R_cusp
  obtain ⟨C_bd, hC_bd, ρ, hρ_pos, hO7⟩ := R_cusp_O7
  let m_R : ENNReal := min r_R (ENNReal.ofReal (min ρ 1))
  have hm_pos : 0 < m_R := lt_min hp_R.r_pos (ENNReal.ofReal_pos.2 (lt_min hρ_pos one_pos))
  have hm_ne_top : m_R ≠ ⊤ := (min_le_right r_R _).trans_lt ENNReal.ofReal_lt_top |>.ne
  let δ₀ : ℝ := m_R.toReal / 2
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact half_pos (ENNReal.toReal_pos hm_pos.ne' hm_ne_top)
  have hδ₀_lt_m : ENNReal.ofReal δ₀ < m_R := by
    rw [← ENNReal.ofReal_toReal hm_ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hm_pos.ne' hm_ne_top) |>.2
      (half_lt_self (ENNReal.toReal_pos hm_pos.ne' hm_ne_top))
  have hδ₀_lt_rR : ENNReal.ofReal δ₀ < r_R := hδ₀_lt_m.trans_le (min_le_left _ _)
  have hδ₀_lt_ρ : δ₀ < ρ := by
    have h1 : ENNReal.ofReal δ₀ < ENNReal.ofReal (min ρ 1) := hδ₀_lt_m.trans_le (min_le_right _ _)
    have h2 : δ₀ < min ρ 1 := (ENNReal.ofReal_lt_ofReal_iff (lt_min hρ_pos one_pos)).1 h1
    exact h2.trans_le (min_le_left _ _)
  have hδ₀_lt_one : δ₀ < 1 := by
    have h1 : ENNReal.ofReal δ₀ < ENNReal.ofReal (min ρ 1) := hδ₀_lt_m.trans_le (min_le_right _ _)
    have h2 : δ₀ < min ρ 1 := (ENNReal.ofReal_lt_ofReal_iff (lt_min hρ_pos one_pos)).1 h1
    exact h2.trans_le (min_le_right _ _)
  let c_R : ℕ → ℂ := fun k => p_R k (fun _ => 1)
  have hp_R_eq : ∀ (k : ℕ) (u : ℂ), p_R k (fun _ => u) = c_R k * u ^ k := fun k u => by
    have hsm := (p_R k).map_smul_univ (fun _ : Fin k => u) (fun _ : Fin k => (1 : ℂ))
    simp only [smul_eq_mul, mul_one] at hsm
    rw [hsm, Fin.prod_const, mul_comm]
  have hR_hasSum : ∀ u ∈ Metric.ball (0 : ℂ) δ₀, HasSum (fun k : ℕ => c_R k * u ^ k) (R_cusp u) := by
    intro u hu
    have hu_lt : ‖u‖ < δ₀ := by simpa using hu
    have hu_eball : u ∈ Metric.eball (0 : ℂ) r_R := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hn : (‖u‖₊ : ENNReal) < ENNReal.ofReal δ₀ := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).2 hu_lt
      exact hn.trans hδ₀_lt_rR
    simpa [hp_R_eq] using hp_R.hasSum hu_eball
  have hc_sum_δ : Summable (fun k : ℕ => ‖c_R k‖ * (δ₀ / 2) ^ k) := by
    have h_mem : ((δ₀ / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hs := (hR_hasSum _ h_mem).summable.norm
    refine hs.congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc_zero : ∀ k : ℕ, k < 7 → c_R k = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let C_tail : ℝ := (∑' m : ℕ, ‖c_R (m + (k + 1))‖ * (δ₀ / 2) ^ (m + (k + 1))) / (δ₀ / 2) ^ (k + 1)
      have hC_tail : 0 ≤ C_tail := by dsimp [C_tail]; positivity
      by_contra hne
      have hck_pos : 0 < ‖c_R k‖ := norm_pos_iff.2 hne
      let t : ℝ := min (δ₀ / 2) (‖c_R k‖ / (2 * (C_bd + C_tail + 1)))
      have ht_pos : 0 < t := lt_min (half_pos hδ₀_pos) (by positivity)
      have ht_half : t ≤ δ₀ / 2 := min_le_left _ _
      have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        linarith
      have ht_norm : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h_ts := (hR_hasSum (t : ℂ) ht_ball).tsum_eq.symm
      have ht_tail := norm_tsum_tail_le (c := c_R) (half_pos hδ₀_pos) (k + 1) hc_sum_δ
        (h := (t : ℂ)) (by rw [ht_norm]; exact ht_half)
      have h_sum_eq : (∑' n : ℕ, c_R n * (t : ℂ) ^ n) =
          (∑ j ∈ Finset.range (k + 1), c_R j * (t : ℂ) ^ j) +
            ∑' m : ℕ, c_R (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) := by
        rw [← (hR_hasSum (t : ℂ) ht_ball).summable.sum_add_tsum_nat_add (k + 1)]
      have h_fin_eq : (∑ j ∈ Finset.range (k + 1), c_R j * (t : ℂ) ^ j) = c_R k * (t : ℂ) ^ k := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
        intro j hj
        have hjk : j < k := Finset.mem_range.1 hj
        rw [ih j hjk (by omega), zero_mul]
      have hR_val : R_cusp (t : ℂ) =
          c_R k * (t : ℂ) ^ k + ∑' m : ℕ, c_R (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) := by
        rw [h_ts, h_sum_eq, h_fin_eq]
      have hck_bd : ‖c_R k‖ * t ^ k ≤ (C_bd + C_tail) * t ^ (k + 1) := by
        have h1 : ‖c_R k * (t : ℂ) ^ k‖ = ‖c_R k‖ * t ^ k := by
          rw [norm_mul, norm_pow, ht_norm]
        have h2 : ‖c_R k * (t : ℂ) ^ k‖ ≤ ‖R_cusp (t : ℂ)‖ +
            ‖∑' m : ℕ, c_R (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1))‖ := by
          have heq : c_R k * (t : ℂ) ^ k =
              R_cusp (t : ℂ) - ∑' m : ℕ, c_R (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1)) := by
            rw [hR_val]; ring
          rw [heq]
          exact norm_sub_le _ _
        have h3 : ‖R_cusp (t : ℂ)‖ ≤ C_bd * t ^ (k + 1) := by
          have hO := hO7 (t : ℂ) (by rw [ht_norm]; linarith)
          rw [ht_norm] at hO
          have ht1 : t ≤ 1 := ht_half.trans (by linarith)
          have h7 : (7 : ℕ) = (k + 1) + (7 - (k + 1)) := by omega
          have hpow : t ^ 7 ≤ t ^ (k + 1) := by
            conv_lhs => rw [h7, pow_add]
            exact mul_le_of_le_one_right (pow_nonneg ht_pos.le _) (pow_le_one₀ ht_pos.le ht1)
          exact hO.trans (mul_le_mul_of_nonneg_left hpow hC_bd.le)
        have h4 : ‖∑' m : ℕ, c_R (m + (k + 1)) * (t : ℂ) ^ (m + (k + 1))‖ ≤ C_tail * t ^ (k + 1) := by
          dsimp [C_tail]
          rw [ht_norm] at ht_tail
          exact ht_tail.2
        linarith
      have h_tk_pos : 0 < t ^ k := pow_pos ht_pos k
      have h_lin : ‖c_R k‖ ≤ (C_bd + C_tail) * t := by
        have h_eq : (C_bd + C_tail) * t ^ (k + 1) = ((C_bd + C_tail) * t) * t ^ k := by
          rw [pow_succ]; ring
        rw [h_eq] at hck_bd
        exact le_of_mul_le_mul_right hck_bd h_tk_pos
      have h_t_le : t ≤ ‖c_R k‖ / (2 * (C_bd + C_tail + 1)) := min_le_right _ _
      have h_contra : (C_bd + C_tail) * t ≤ (C_bd + C_tail) * (‖c_R k‖ / (2 * (C_bd + C_tail + 1))) := by
        gcongr
      have h_half : (C_bd + C_tail) * (‖c_R k‖ / (2 * (C_bd + C_tail + 1))) < ‖c_R k‖ := by
        have hden_pos : 0 < 2 * (C_bd + C_tail + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        nlinarith [hck_pos]
      linarith
  let A_cusp (u : ℂ) : ℂ := ∑' m : ℕ, c_R (m + 7) * u ^ m
  have hA_summable : ∀ u : ℂ, ‖u‖ < δ₀ → Summable (fun m : ℕ => c_R (m + 7) * u ^ m) := by
    intro u hu
    let r : ℝ := (‖u‖ + δ₀) / 2
    have hur : ‖u‖ < r := by dsimp [r]; linarith
    have hrδ : r < δ₀ := by dsimp [r]; linarith
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg u) hur
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrδ
    have hs_r : Summable (fun m : ℕ => ‖c_R (m + 7) * (r : ℂ) ^ (m + 7)‖) :=
      (summable_nat_add_iff 7).2 (hR_hasSum (r : ℂ) hr_ball).summable.norm
    refine .of_norm_bounded (hs_r.mul_left (r ^ 7)⁻¹) fun m => ?_
    calc
      ‖c_R (m + 7) * u ^ m‖ = ‖c_R (m + 7)‖ * ‖u‖ ^ m := by rw [norm_mul, norm_pow]
      _ ≤ ‖c_R (m + 7)‖ * r ^ m := by gcongr
      _ = (r ^ 7)⁻¹ * ‖c_R (m + 7) * (r : ℂ) ^ (m + 7)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, pow_add]
          field_simp [(pow_pos hr0 7).ne']
  have hA_fp : HasFPowerSeriesOnBall A_cusp
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ => c_R (m + 7)) 0 (ENNReal.ofReal δ₀) := by
    constructor
    · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      lift r to NNReal using hr.ne_top
      apply FormalMultilinearSeries.le_radius_of_summable
      have hr' : (r : ℝ) < δ₀ := by
        rw [← ENNReal.ofReal_coe_nnreal] at hr
        exact (ENNReal.ofReal_lt_ofReal_iff hδ₀_pos).1 hr
      have hc : ‖((r : ℝ) : ℂ)‖ < δ₀ := by
        simpa [Complex.norm_real, Real.norm_of_nonneg r.2] using hr'
      simpa [norm_mul, mul_comm] using (hA_summable _ hc).norm
    · exact ENNReal.ofReal_pos.2 hδ₀_pos
    · intro z hz
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff hδ₀_pos] at hz
      simpa [A_cusp, mul_comm] using (hA_summable z hz).hasSum
  refine ⟨δ₀, A_cusp, hδ₀_pos, ?_, ?_⟩
  · simpa [Metric.eball_ofReal, hδ₀_pos.le] using hA_fp.analyticOnNhd
  · intro u hu
    have hR := (hR_hasSum u hu).tsum_eq.symm
    have h_split : (∑' k : ℕ, c_R k * u ^ k) =
        (∑ j ∈ Finset.range 7, c_R j * u ^ j) + ∑' m : ℕ, c_R (m + 7) * u ^ (m + 7) := by
      rw [← (hR_hasSum u hu).summable.sum_add_tsum_nat_add 7]
    have h_fin : (∑ j ∈ Finset.range 7, c_R j * u ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hc_zero j (Finset.mem_range.1 hj), zero_mul]
    have h_tail : (∑' m : ℕ, c_R (m + 7) * u ^ (m + 7)) = u ^ 7 * A_cusp u := by
      unfold A_cusp
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [pow_add]; ring
    rw [hR, h_split, h_fin, zero_add, h_tail]

end SectionD

section SectionE

noncomputable def P_ser (y : ℂ) : ℂ :=
  ((d_val ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * (1 - y) ^ ((1 / 3 : ℝ) : ℂ) +
    ((d_val ^ ((1 : ℝ) / 3) / 8 : ℝ) : ℂ) * (1 - y) ^ ((4 / 3 : ℝ) : ℂ) -
    ((3 / 28 * d_val ^ ((5 : ℝ) / 3) : ℝ) : ℂ) * (1 - y) ^ ((5 / 3 : ℝ) : ℂ)

noncomputable def r_fun (C : PowerSeries ℝ) (y : ℂ) : ℂ :=
  f_series C y - P_ser y

noncomputable def α_coeff (C : PowerSeries ℝ) (k : ℕ) : ℂ :=
  ((PowerSeries.coeff (4 * k) C * R_val ^ (4 * k) -
    (d_val ^ ((1 : ℝ) / 3) * bin_real (1 / 3) k +
      d_val ^ ((1 : ℝ) / 3) / 8 * bin_real (4 / 3) k -
      (3 / 28) * d_val ^ ((5 : ℝ) / 3) * bin_real (5 / 3) k) : ℝ) : ℂ)

lemma r_fun_hasSum {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun k : ℕ => α_coeff C k * y ^ k) (r_fun C y) := by
  have hf := (summable_f_series hC0 hT0 hTd hCd hy).hasSum
  have hs1 := (one_sub_cpow_hasSum (s := 1 / 3) hy).mul_left ((d_val ^ ((1 : ℝ) / 3) : ℝ) : ℂ)
  have hs2 := (one_sub_cpow_hasSum (s := 4 / 3) hy).mul_left ((d_val ^ ((1 : ℝ) / 3) / 8 : ℝ) : ℂ)
  have hs3 := (one_sub_cpow_hasSum (s := 5 / 3) hy).mul_left ((3 / 28 * d_val ^ ((5 : ℝ) / 3) : ℝ) : ℂ)
  have htot := hf.sub ((hs1.add hs2).sub hs3)
  refine htot.congr_fun fun k => ?_
  dsimp [α_coeff]
  push_cast
  ring

noncomputable def u_map (y : ℂ) : ℂ :=
  Complex.exp ((1 / 3 : ℂ) * Complex.log (1 - y))

lemma slitPlane_one_sub_of_norm_lt_one {y : ℂ} (hy : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : y.re ≤ ‖y‖ := Complex.re_le_norm y
  simp only [Complex.sub_re, Complex.one_re]
  linarith

lemma u_map_cube {y : ℂ} (hy : ‖y‖ < 1) : u_map y ^ 3 = 1 - y := by
  have hnz : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hy)
  unfold u_map
  rw [← Complex.exp_nat_mul]
  have h3 : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (1 - y)) = Complex.log (1 - y) := by
    norm_num; ring
  rw [h3, Complex.exp_log hnz]

lemma norm_u_map {y : ℂ} (hy : ‖y‖ < 1) : ‖u_map y‖ = ‖1 - y‖ ^ ((1 : ℝ) / 3) := by
  have hnz : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hy)
  have hnorm_pos : 0 < ‖1 - y‖ := norm_pos_iff.2 hnz
  unfold u_map
  rw [Complex.norm_exp, Complex.mul_re, Complex.log_re]
  have h1 : (1 / 3 : ℂ).re = 1 / 3 := by norm_num
  have h2 : (1 / 3 : ℂ).im = 0 := by norm_num
  rw [h1, h2, zero_mul, sub_zero, Real.rpow_def_of_pos hnorm_pos, mul_comm]

lemma u_map_pow_eq_cpow {y : ℂ} (hy : ‖y‖ < 1) (m : ℕ) :
    u_map y ^ m = (1 - y) ^ ((m / 3 : ℝ) : ℂ) := by
  have hnz : 1 - y ≠ 0 := Complex.slitPlane_ne_zero (slitPlane_one_sub_of_norm_lt_one hy)
  unfold u_map
  rw [← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hnz]
  congr 1
  push_cast
  ring

lemma P_poly_u_map {y : ℂ} (hy : ‖y‖ < 1) : P_poly (u_map y) = P_ser y := by
  unfold P_poly P_ser
  have h1 := u_map_pow_eq_cpow hy 1
  have h4 := u_map_pow_eq_cpow hy 4
  have h5 := u_map_pow_eq_cpow hy 5
  simp only [pow_one] at h1
  rw [h4, h5, h1]
  have ha1 : a_val = ((d_val ^ ((1 : ℝ) / 3) : ℝ) : ℂ) := rfl
  have ha5 : a_val ^ 5 = ((d_val ^ ((5 : ℝ) / 3) : ℝ) : ℂ) := by
    unfold a_val
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast (d_val ^ ((1 : ℝ) / 3)) 5,
      ← Real.rpow_mul d_pos.le]
    norm_num
  rw [ha5]
  push_cast
  rw [ha1]

lemma analyticOnNhd_u_map : AnalyticOnNhd ℂ u_map (Metric.ball (0 : ℂ) 1) := by
  intro y hy
  have hy1 : ‖y‖ < 1 := by simpa using hy
  have hsub : AnalyticAt ℂ (fun z : ℂ => 1 - z) y := analyticAt_const.sub analyticAt_id
  have hlog : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 - z)) y :=
    hsub.clog (slitPlane_one_sub_of_norm_lt_one hy1)
  exact (analyticAt_const.mul hlog).cexp

lemma cusp_identity_on_U {C T : PowerSeries ℝ}
    (hC0 : PowerSeries.constantCoeff C = 1)
    (hT0 : PowerSeries.constantCoeff T = 0)
    (hTd : PowerSeries.derivative ℝ T = 1 + T ^ 4)
    (hCd : PowerSeries.derivative ℝ C = -(T ^ 3) * C)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (A_cusp : ℂ → ℂ)
    (_hA_an : AnalyticOnNhd ℂ A_cusp (Metric.ball 0 δ₀))
    (hR_fac : ∀ u ∈ Metric.ball (0 : ℂ) δ₀, R_cusp u = u ^ 7 * A_cusp u) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ y ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) ε,
        ‖u_map y‖ < δ₀ / 2 ∧ r_fun C y = u_map y ^ 7 * A_cusp (u_map y)) := by
  -- analyticity of C_cusp on ball 0 ρ_C
  obtain ⟨p_C, r_C, hp_C⟩ := analyticAt_C_cusp
  have hrC_pos : 0 < min r_C 1 := lt_min hp_C.r_pos one_pos
  let ρ_C : ℝ := (min r_C 1).toReal / 2
  have hρC_ne_top : min r_C 1 ≠ ⊤ := (min_le_right _ _).trans_lt ENNReal.coe_lt_top |>.ne
  have hρC_pos : 0 < ρ_C := half_pos (ENNReal.toReal_pos hrC_pos.ne' hρC_ne_top)
  have hρC_lt : ENNReal.ofReal ρ_C < r_C := by
    have h1 : ENNReal.ofReal ρ_C < min r_C 1 := by
      rw [← ENNReal.ofReal_toReal hρC_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hrC_pos.ne' hρC_ne_top)).2
        (half_lt_self (ENNReal.toReal_pos hrC_pos.ne' hρC_ne_top))
    exact h1.trans_le (min_le_left _ _)
  have hC_an_ball : AnalyticOnNhd ℂ C_cusp (Metric.ball 0 ρ_C) := by
    have hsub : Metric.ball (0 : ℂ) ρ_C ⊆ Metric.eball (0 : ℂ) r_C := fun u hu => by
      have hu_lt : ‖u‖ < ρ_C := by simpa using hu
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal]
      exact ((ENNReal.ofReal_lt_ofReal_iff hρC_pos).2 hu_lt).trans hρC_lt
    exact fun u hu => hp_C.analyticAt_of_mem (hsub hu)
  let ρ_u : ℝ := min (δ₀ / 2) ρ_C
  have hρu_pos : 0 < ρ_u := lt_min (half_pos hδ₀_pos) hρC_pos
  let ε : ℝ := min (1 / 2) (ρ_u ^ 3)
  have hε_pos : 0 < ε := lt_min (by norm_num) (pow_pos hρu_pos 3)
  -- Check ρ_Ψ, ρ_G, ρ_Φ for real interval
  obtain ⟨ρ_Ψ, hρΨ_pos, hρΨ_sub⟩ := Metric.isOpen_iff.1 eΨ.open_source 0 zero_mem_eΨ_source
  have hev_G : ∀ᶠ w in 𝓝 (0 : ℂ), ‖G_tilde (w ^ 4) - 1‖ < 1 / 2 := by
    have hcont : ContinuousAt (fun w : ℂ => G_tilde (w ^ 4)) 0 :=
      (analyticAt_G_tilde.comp_of_eq (analyticAt_id.pow 4) (by norm_num)).continuousAt
    have hval : (fun w : ℂ => G_tilde (w ^ 4)) 0 = 1 := by
      change G_tilde ((0 : ℂ) ^ 4) = 1
      rw [show (0 : ℂ) ^ 4 = 0 by norm_num, G_tilde_zero]
    have hb : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 ((fun w : ℂ => G_tilde (w ^ 4)) 0) := by
      rw [hval]; exact Metric.ball_mem_nhds (1 : ℂ) (by norm_num)
    exact Filter.mem_of_superset (hcont.preimage_mem_nhds hb) fun z hz => by
      simpa [Complex.dist_eq] using hz
  obtain ⟨ρ_G, hρG_pos, hρG_ball⟩ := Metric.eventually_nhds_iff_ball.1 hev_G
  have hev_Φ : ∀ᶠ h in 𝓝 (0 : ℂ), ‖Φ h - 1‖ < 1 / 2 := by
    have hcont : ContinuousAt Φ 0 := analyticAt_Φ.continuousAt
    have hb : Metric.ball (1 : ℂ) (1 / 2) ∈ 𝓝 (Φ 0) := by
      rw [Φ_zero]; exact Metric.ball_mem_nhds (1 : ℂ) (by norm_num)
    exact Filter.mem_of_superset (hcont.preimage_mem_nhds hb) fun z hz => by
      simpa [Complex.dist_eq] using hz
  obtain ⟨ρ_Φ, hρΦ_pos, hρΦ_ball⟩ := Metric.eventually_nhds_iff_ball.1 hev_Φ
  -- Choose y₀ ∈ (0, 1) close to 1 so real interval (y₀, 1) ⊆ U satisfies all real conditions
  let ρ_w : ℝ := min 1 (min ρ_Ψ ρ_G)
  have hρw_pos : 0 < ρ_w := lt_min one_pos (lt_min hρΨ_pos hρG_pos)
  obtain ⟨x_T, hxT⟩ := (tendsto_T_real_atTop.eventually (eventually_gt_atTop (1 / ρ_w))).exists_mem
  -- Wait: use eventually_nhdsWithin_iff on tendsto_T_real_atTop
  have hev_x : ∀ᶠ x in 𝓝[<] R_val,
      F_antideriv 1 < x ∧
      (T_real x)⁻¹ < ρ_w ∧
      1 - (x / R_val) ^ 4 < min ε (min ρ_Φ 1) := by
    have hF1 : F_antideriv 1 < R_val := F_antideriv_lt_R 1
    have h1 : ∀ᶠ x in 𝓝[<] R_val, F_antideriv 1 < x :=
      nhdsWithin_le_nhds (eventually_gt_nhds hF1)
    have h2 : ∀ᶠ x in 𝓝[<] R_val, 1 / ρ_w < T_real x :=
      tendsto_T_real_atTop.eventually (eventually_gt_atTop (1 / ρ_w))
    have h2' : ∀ᶠ x in 𝓝[<] R_val, (T_real x)⁻¹ < ρ_w := by
      filter_upwards [h2] with x hx
      have hT_pos : 0 < T_real x := lt_trans (by positivity) hx
      exact (inv_lt_comm₀ hT_pos hρw_pos).2 (by simpa [one_div] using hx)
    have h3_tend : Tendsto (fun x : ℝ => 1 - (x / R_val) ^ 4) (𝓝[<] R_val) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => 1 - (x / R_val) ^ 4) (𝓝 R_val) (𝓝 (1 - (R_val / R_val) ^ 4)) :=
        (continuous_const.sub ((continuous_id.div_const R_val).pow 4)).continuousAt.tendsto
      rw [div_self R_pos.ne', one_pow, sub_self] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ x in 𝓝[<] R_val, 1 - (x / R_val) ^ 4 < min ε (min ρ_Φ 1) :=
      h3_tend.eventually (eventually_lt_nhds (lt_min hε_pos (lt_min hρΦ_pos one_pos)))
    exact h1.and (h2'.and h3)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_x
  obtain ⟨δ_x, hδx_pos, hδx_prop⟩ := hev_x
  let x₀ : ℝ := max (R_val / 2) (R_val - δ_x / 2)
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (half_pos R_pos) (le_max_left _ _)
  have hx₀_lt : x₀ < R_val := max_lt (half_lt_self R_pos) (by linarith)
  have hx₀_dist : dist x₀ R_val < δ_x := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx₀_lt), neg_sub]
    have : R_val - δ_x / 2 ≤ x₀ := le_max_right _ _
    linarith
  obtain ⟨hx₀_F1, _, _⟩ := hδx_prop hx₀_dist hx₀_lt
  let y₀ : ℝ := (x₀ / R_val) ^ 4
  have hy₀_pos : 0 < y₀ := pow_pos (div_pos hx₀_pos R_pos) 4
  have hy₀_lt1 : y₀ < 1 := pow_lt_one₀ (div_nonneg hx₀_pos.le R_pos.le) ((div_lt_one R_pos).2 hx₀_lt) (by decide)
  -- For any real y in (y₀, 1), x = R_val * y^(1/4) lies in (x₀, R_val)
  have h_real_match : ∀ y : ℝ, y₀ < y → y < 1 →
      ((y : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) ε) ∧
      f_series C (y : ℂ) = C_cusp (u_map (y : ℂ)) := by
    intro y hy0 hy1
    let x : ℝ := R_val * y ^ ((1 : ℝ) / 4)
    have hy_pos : 0 < y := hy₀_pos.trans hy0
    have hx_gt_x0 : x₀ < x := by
      dsimp [x, y₀] at *
      have hx0_eq : x₀ = R_val * ((x₀ / R_val) ^ 4) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hx₀_pos.le R_pos.le)]
        norm_num
        field_simp [R_pos.ne']
      rw [hx0_eq]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (pow_nonneg (div_nonneg hx₀_pos.le R_pos.le) 4) hy0 (by norm_num)) R_pos
    have hx_lt_R : x < R_val := by
      dsimp [x]
      have h1 : y ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one hy_pos.le hy1 (by norm_num)
      simpa using mul_lt_mul_of_pos_left h1 R_pos
    have hx_dist : dist x R_val < δ_x := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx_lt_R), neg_sub]
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx₀_lt), neg_sub] at hx₀_dist
      linarith
    obtain ⟨hx_F1, hw_lt_ρw, h1y_lt⟩ := hδx_prop hx_dist hx_lt_R
    have hy_eq : (x / R_val) ^ 4 = y := by
      dsimp [x]
      rw [mul_div_cancel_left₀ _ R_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
      norm_num
    rw [hy_eq] at h1y_lt
    have hy_mem_U : (y : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) ε := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]; exact hy1
      · rw [Metric.mem_ball, Complex.dist_eq, show (y : ℂ) - 1 = -((1 - y : ℝ) : ℂ) by push_cast; ring,
          norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact h1y_lt.trans_le (min_le_left _ _)
    refine ⟨hy_mem_U, ?_⟩
    have h_f_real := f_series_eq_real hC0 hT0 hTd hCd hx_F1 hx_lt_R
    dsimp only at h_f_real
    rw [hy_eq] at h_f_real
    obtain ⟨hw0, hw1, _, _, hG_eq, hf_val⟩ := h_f_real
    let w : ℝ := (T_real x)⁻¹
    have hw_norm_ρw : ‖(w : ℂ)‖ < ρ_w := by
      rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]
      exact hw_lt_ρw
    have hw_src : (w : ℂ) ∈ eΨ.source :=
      hρΨ_sub (by simpa using hw_norm_ρw.trans_le (hρw_pos.le.trans_eq rfl |> fun _ =>
        (min_le_right _ _).trans (min_le_left _ _)))
    -- G_tilde ((w : ℂ)^4) is positive real
    have hw4_norm : ‖(w : ℂ) ^ 4‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le]
      exact pow_lt_one₀ hw0.le hw1 (by decide)
    have hG_tilde_real : ∃ g_r : ℝ, 0 < g_r ∧ G_tilde ((w : ℂ) ^ 4) = (g_r : ℂ) := by
      let g_r : ℝ := ∑' m : ℕ, ((3 * (-1 : ℝ) ^ m) / (4 * (m : ℝ) + 3)) * (w ^ 4) ^ m
      have hG_eq_c : G_tilde ((w : ℂ) ^ 4) = (g_r : ℂ) := by
        unfold G_tilde
        dsimp [g_r]
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun m => ?_
        push_cast; ring
      have hG_bd := hρG_ball (w : ℂ) (by simpa using hw_norm_ρw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      rw [hG_eq_c, show (g_r : ℂ) - 1 = ((g_r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at hG_bd
      exact ⟨g_r, by linarith, hG_eq_c⟩
    obtain ⟨g_r, hg_r_pos, hg_r_eq⟩ := hG_tilde_real
    -- Φ (1 - y) is positive real
    have h1y_pos : 0 < 1 - y := by linarith
    have hΦ_real : ∃ φ_r : ℝ, 0 < φ_r ∧ Φ ((1 - y : ℝ) : ℂ) = (φ_r : ℂ) := by
      let φ_r : ℝ := ∑' m : ℕ, ((-4 : ℝ) * bin_real (1 / 4) (m + 1)) * (1 - y) ^ m
      have hΦ_eq_c : Φ ((1 - y : ℝ) : ℂ) = (φ_r : ℂ) := by
        unfold Φ
        dsimp [φ_r]
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun m => ?_
        push_cast; ring
      have hΦ_bd := hρΦ_ball ((1 - y : ℝ) : ℂ) (by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h1y_pos.le]
        exact h1y_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [hΦ_eq_c, show (φ_r : ℂ) - 1 = ((φ_r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_lt] at hΦ_bd
      exact ⟨φ_r, by linarith, hΦ_eq_c⟩
    obtain ⟨φ_r, hφ_r_pos, hφ_r_eq⟩ := hΦ_real
    -- u_map (y : ℂ) = ((1 - y)^(1/3) : ℝ)
    let u_r : ℝ := (1 - y) ^ ((1 : ℝ) / 3)
    have hu_r_pos : 0 < u_r := Real.rpow_pos_of_pos h1y_pos _
    have hu_map_real : u_map (y : ℂ) = (u_r : ℂ) := by
      unfold u_map
      dsimp [u_r]
      have heq1 : (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) := by push_cast; ring
      rw [heq1, ← Complex.ofReal_log h1y_pos.le,
        show (1 / 3 : ℂ) * ((Real.log (1 - y) : ℝ) : ℂ) = (((1 / 3 : ℝ) * Real.log (1 - y) : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Real.rpow_def_of_pos h1y_pos, mul_comm]
    have hu_r_cube : u_r ^ 3 = 1 - y := by
      dsimp [u_r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1y_pos.le]
      norm_num
    -- Both Ψ (w : ℂ) and Θ (u_map (y : ℂ)) are positive real casts with equal cubes
    let ψ_r : ℝ := w * Real.exp ((1 / 3 : ℝ) * Real.log g_r)
    have hψ_pos : 0 < ψ_r := mul_pos hw0 (Real.exp_pos _)
    have hΨ_eq : Ψ (w : ℂ) = (ψ_r : ℂ) := by
      unfold Ψ
      rw [hg_r_eq, ← Complex.ofReal_log hg_r_pos.le,
        show (1 / 3 : ℂ) * ((Real.log g_r : ℝ) : ℂ) = (((1 / 3 : ℝ) * Real.log g_r : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    let θ_r : ℝ := d_val ^ ((1 : ℝ) / 3) * u_r * Real.exp ((1 / 3 : ℝ) * Real.log φ_r)
    have hθ_pos : 0 < θ_r := mul_pos (mul_pos (Real.rpow_pos_of_pos d_pos _) hu_r_pos) (Real.exp_pos _)
    have hΘ_eq : Θ (u_map (y : ℂ)) = (θ_r : ℂ) := by
      unfold Θ a_val
      rw [hu_map_real, show (u_r : ℂ) ^ 3 = ((u_r ^ 3 : ℝ) : ℂ) by push_cast; ring, hu_r_cube,
        hφ_r_eq, ← Complex.ofReal_log hφ_r_pos.le,
        show (1 / 3 : ℂ) * ((Real.log φ_r : ℝ) : ℂ) = (((1 / 3 : ℝ) * Real.log φ_r : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    -- Compare cubes:
    have hΨ_cube : Ψ (w : ℂ) ^ 3 = 3 * G_c (w : ℂ) := by
      unfold Ψ
      rw [mul_pow, ← Complex.exp_nat_mul]
      have h3 : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (G_tilde ((w : ℂ) ^ 4))) =
          Complex.log (G_tilde ((w : ℂ) ^ 4)) := by norm_num; ring
      have hG_nz : G_tilde ((w : ℂ) ^ 4) ≠ 0 := by
        rw [hg_r_eq]; exact Complex.ofReal_ne_zero.2 hg_r_pos.ne'
      rw [h3, Complex.exp_log hG_nz, three_mul_G_c_eq (by
        rw [Complex.norm_real, Real.norm_of_nonneg hw0.le]; exact hw1)]
    have hGc_real : G_c (w : ℂ) = (G_r w : ℂ) := by
      unfold G_c G_r
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun m => ?_
      push_cast; ring
    have hΘ_cube : Θ (u_map (y : ℂ)) ^ 3 =
        3 * (R_val : ℂ) * (1 - (1 - (u_map (y : ℂ)) ^ 3) ^ ((1 / 4 : ℝ) : ℂ)) := by
      unfold Θ
      rw [mul_pow, mul_pow, a_val_cube, ← Complex.exp_nat_mul]
      have h3 : ((3 : ℕ) : ℂ) * ((1 / 3 : ℂ) * Complex.log (Φ (u_map (y : ℂ) ^ 3))) =
          Complex.log (Φ (u_map (y : ℂ) ^ 3)) := by norm_num; ring
      have hu3_eq : u_map (y : ℂ) ^ 3 = ((1 - y : ℝ) : ℂ) := by
        rw [hu_map_real, ← Complex.ofReal_pow, hu_r_cube]
      have hΦ_nz : Φ (u_map (y : ℂ) ^ 3) ≠ 0 := by
        rw [hu3_eq, hφ_r_eq]; exact Complex.ofReal_ne_zero.2 hφ_r_pos.ne'
      have hu3_norm : ‖u_map (y : ℂ) ^ 3‖ < 1 := by
        rw [hu3_eq, Complex.norm_real, Real.norm_of_nonneg h1y_pos.le]
        exact h1y_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [h3, Complex.exp_log hΦ_nz, three_R_one_sub_eq hu3_norm]
    have h1y_cpow : (1 - (u_map (y : ℂ)) ^ 3) ^ ((1 / 4 : ℝ) : ℂ) = ((y ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
      rw [u_map_cube (by rw [Complex.norm_real, Real.norm_of_nonneg hy_pos.le]; exact hy1)]
      have heq : 1 - (1 - (y : ℂ)) = (y : ℂ) := by ring
      rw [heq, ← Complex.ofReal_cpow hy_pos.le]
    have h_cubes : ψ_r ^ 3 = θ_r ^ 3 := by
      apply Complex.ofReal_injective
      push_cast
      rw [← hΨ_eq, ← hΘ_eq, hΨ_cube, hGc_real, hΘ_cube, h1y_cpow, hG_eq]
      push_cast; ring
    have hψθ : ψ_r = θ_r := (pow_left_inj₀ hψ_pos.le hθ_pos.le (by decide : (3 : ℕ) ≠ 0)).1 h_cubes
    have hΨΘ : Ψ (w : ℂ) = Θ (u_map (y : ℂ)) := by
      rw [hΨ_eq, hΘ_eq, hψθ]
    have hw_cusp_eq : w_cusp (u_map (y : ℂ)) = (w : ℂ) := by
      unfold w_cusp
      rw [← hΨΘ]
      exact eΨ.left_inv hw_src
    rw [hf_val, C_cusp, hw_cusp_eq]
    have h1w4_pos : 0 < 1 + w ^ 4 := by positivity
    have hlog_w : Complex.log (1 + (w : ℂ) ^ 4) = ((Real.log (1 + w ^ 4) : ℝ) : ℂ) := by
      rw [show (1 + (w : ℂ) ^ 4) = ((1 + w ^ 4 : ℝ) : ℂ) by push_cast; ring]
      exact (Complex.ofReal_log h1w4_pos.le).symm
    rw [hlog_w,
      show -(1 / 4 : ℂ) * ((Real.log (1 + w ^ 4) : ℝ) : ℂ) =
        (((-(1 : ℝ) / 4) * Real.log (1 + w ^ 4) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Real.rpow_def_of_pos h1w4_pos]
    congr 1; dsimp [w]; ring
  -- Now extend to all of U := ball 0 1 ∩ ball 1 ε via Identity Theorem
  refine ⟨ε, hε_pos, fun y hy => ?_⟩
  have hy_ball1 : y ∈ Metric.ball (0 : ℂ) 1 := hy.1
  have hy_ballε : y ∈ Metric.ball (1 : ℂ) ε := hy.2
  have hy1_lt : ‖y‖ < 1 := by simpa using hy_ball1
  have hyε_lt : ‖1 - y‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hy_ballε
  have hu_lt_ρu : ‖u_map y‖ < ρ_u := by
    rw [norm_u_map hy1_lt]
    have h1 : ‖1 - y‖ < ρ_u ^ 3 := hyε_lt.trans_le (min_le_right _ _)
    calc
      ‖1 - y‖ ^ ((1 : ℝ) / 3) < (ρ_u ^ 3) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (norm_nonneg _) h1 (by norm_num)
      _ = ρ_u := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρu_pos.le]
        norm_num
  have hu_lt_δ₀_half : ‖u_map y‖ < δ₀ / 2 := hu_lt_ρu.trans_le (min_le_left _ _)
  have hu_lt_δ₀ : u_map y ∈ Metric.ball (0 : ℂ) δ₀ := by
    rw [mem_ball_zero_iff]; linarith
  refine ⟨hu_lt_δ₀_half, ?_⟩
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) ε
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hU_pre : IsPreconnected U :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball (1 : ℂ) ε)).isPreconnected
  have hf_an : AnalyticOnNhd ℂ (f_series C) U :=
    (hasFPowerSeriesOnBall_f_series hC0 hT0 hTd hCd).analyticOnNhd.mono fun z hz => by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff,
        ← NNReal.coe_lt_coe]
      simpa using hz.1
  have hCu_an : AnalyticOnNhd ℂ (fun z => C_cusp (u_map z)) U := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz.1
    have hzε : ‖1 - z‖ < ε := by simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hz.2
    have huz : ‖u_map z‖ < ρ_C := by
      rw [norm_u_map hz1]
      have h1 : ‖1 - z‖ < ρ_u ^ 3 := hzε.trans_le (min_le_right _ _)
      have h2 : ‖1 - z‖ ^ ((1 : ℝ) / 3) < ρ_u := by
        calc
          ‖1 - z‖ ^ ((1 : ℝ) / 3) < (ρ_u ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow (norm_nonneg _) h1 (by norm_num)
          _ = ρ_u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hρu_pos.le]; norm_num
      exact h2.trans_le (min_le_right _ _)
    exact (hC_an_ball _ (by simpa using huz)).comp (analyticOnNhd_u_map z hz.1)
  let y_mid : ℝ := (y₀ + 1) / 2
  have hy_mid_mem : (y_mid : ℂ) ∈ U :=
    (h_real_match y_mid (by dsimp [y_mid]; linarith) (by dsimp [y_mid]; linarith)).1
  have h_freq : ∃ᶠ z in 𝓝[≠] (y_mid : ℂ), f_series C z = C_cusp (u_map z) := by
    rw [frequently_iff]
    intro S hS
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
    obtain ⟨V, hV, hVS⟩ := hS
    obtain ⟨δ_v, hδv_pos, hV_ball⟩ := Metric.mem_nhds_iff.1 hV
    let d_y : ℝ := (1 - y₀) / 4
    have hdy_pos : 0 < d_y := by dsimp [d_y]; linarith
    let s_y : ℝ := min d_y (δ_v / 2)
    have hsy_pos : 0 < s_y := lt_min hdy_pos (half_pos hδv_pos)
    let y₁ : ℝ := y_mid + s_y
    have hy₁_gt : y₀ < y₁ := by
      dsimp [y₁, y_mid]; linarith [hsy_pos]
    have hy₁_lt : y₁ < 1 := by
      have hsy : s_y ≤ (1 - y₀) / 4 := min_le_left _ _
      dsimp [y₁, y_mid]
      linarith [hy₀_lt1, hsy]
    have hy₁_ne : (y₁ : ℂ) ≠ (y_mid : ℂ) := by
      intro heq
      have h1 := Complex.ofReal_injective heq
      dsimp [y₁] at h1
      linarith
    have hy₁_V : (y₁ : ℂ) ∈ V := by
      apply hV_ball
      rw [Metric.mem_ball, Complex.dist_eq, show (y₁ : ℂ) - (y_mid : ℂ) = (s_y : ℂ) by
        dsimp [y₁]; push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hsy_pos.le]
      exact (min_le_right d_y (δ_v / 2)).trans_lt (half_lt_self hδv_pos)
    exact ⟨(y₁ : ℂ), hVS ⟨hy₁_V, hy₁_ne⟩, (h_real_match y₁ hy₁_gt hy₁_lt).2⟩
  have h_eqOn := hf_an.eqOn_of_preconnected_of_frequently_eq hCu_an hU_pre hy_mid_mem h_freq
  have hfy : f_series C y = C_cusp (u_map y) := h_eqOn hy
  unfold r_fun
  rw [hfy, ← P_poly_u_map hy1_lt, ← hR_fac _ hu_lt_δ₀]
  unfold R_cusp
  rfl

end SectionE

section SectionF

lemma hasDerivAt_powerSeries_unitBall {g : ℂ → ℂ} {α : ℕ → ℂ}
    (hg : ∀ y : ℂ, ‖y‖ < 1 → HasSum (fun k : ℕ => α k * y ^ k) (g y))
    {y : ℂ} (hy : ‖y‖ < 1) :
    HasDerivAt g (∑' n : ℕ, (((n : ℂ) + 1) * α (n + 1)) * y ^ n) y ∧
      HasSum (fun n : ℕ => (((n : ℂ) + 1) * α (n + 1)) * y ^ n) (deriv g y) := by
  let r : ℝ := (‖y‖ + 1) / 2
  let r₁ : ℝ := (r + 1) / 2
  have hyr : ‖y‖ < r := by dsimp [r]; linarith
  have hrr1 : r < r₁ := by dsimp [r₁, r]; linarith
  have hr1 : r₁ < 1 := by dsimp [r₁, r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg y) hyr
  have hr1_0 : 0 < r₁ := lt_trans hr0 hrr1
  have h_sum_r1 : Summable (fun k : ℕ => ‖α k‖ * r₁ ^ k) := by
    have h1 := (hg (r₁ : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr1_0.le] using hr1)).summable.norm
    refine h1.congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr1_0.le]
  let δ : ℝ := r₁ / r - 1
  have hδ0 : 0 < δ := by
    dsimp [δ]
    rw [sub_pos, one_lt_div hr0]
    exact hrr1
  let u : ℕ → ℝ := fun k => ‖α k‖ * ((k : ℝ) * r ^ (k - 1))
  have hu : Summable u := by
    refine .of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h_sum_r1.mul_left (r * δ)⁻¹)
    rcases k with _ | m
    · simp [u]; positivity
    · have hbern : 1 + ((m + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (m + 1) :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (m + 1)
      have h1δ : (1 + δ) = r₁ / r := by dsimp [δ]; ring
      rw [h1δ, div_pow] at hbern
      have hm_le : ((m + 1 : ℕ) : ℝ) * δ ≤ r₁ ^ (m + 1) / r ^ (m + 1) := by linarith
      have hm_le2 : ((m + 1 : ℕ) : ℝ) * r ^ m ≤ (r * δ)⁻¹ * r₁ ^ (m + 1) := by
        have hmul := mul_le_mul_of_nonneg_right hm_le (pow_nonneg hr0.le (m + 1))
        have hrp : r ^ (m + 1) ≠ 0 := (pow_pos hr0 (m + 1)).ne'
        rw [div_mul_cancel₀ _ hrp] at hmul
        rw [le_inv_mul_iff₀ (mul_pos hr0 hδ0)]
        calc
          r * δ * (((m + 1 : ℕ) : ℝ) * r ^ m) = ((m + 1 : ℕ) : ℝ) * δ * r ^ (m + 1) := by
            rw [pow_succ]; ring
          _ ≤ r₁ ^ (m + 1) := hmul
      dsimp [u]
      calc
        ‖α (m + 1)‖ * (((m + 1 : ℕ) : ℝ) * r ^ m)
          ≤ ‖α (m + 1)‖ * ((r * δ)⁻¹ * r₁ ^ (m + 1)) := by gcongr
        _ = (r * δ)⁻¹ * (‖α (m + 1)‖ * r₁ ^ (m + 1)) := by ring
  have hy_ball : y ∈ Metric.ball (0 : ℂ) r := by simpa using hyr
  have h_ts := hasDerivAt_tsum_of_isPreconnected (u := u) (t := Metric.ball (0 : ℂ) r)
    (g := fun k z => α k * z ^ k)
    (g' := fun k z => α k * ((k : ℂ) * z ^ (k - 1)))
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun k z _ => (hasDerivAt_pow k z).const_mul (α k))
    (fun k z hz => by
      have hz_lt : ‖z‖ < r := by simpa using hz
      dsimp [u]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow : ‖z‖ ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg z) hz_lt.le _
      gcongr)
    (Metric.mem_ball_self hr0)
    (hg 0 (by simp) |>.summable) hy_ball
  have hev_eq : (fun z : ℂ => ∑' k : ℕ, α k * z ^ k) =ᶠ[𝓝 y] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hy : y ∈ Metric.ball (0 : ℂ) 1)] with z hz
    exact (hg z (by simpa using hz)).tsum_eq
  have h_deriv_g : HasDerivAt g (∑' k : ℕ, α k * ((k : ℂ) * y ^ (k - 1))) y :=
    h_ts.congr_of_eventuallyEq hev_eq.symm
  have h_sum_y : Summable (fun k : ℕ => α k * ((k : ℂ) * y ^ (k - 1))) :=
    hu.of_norm_bounded fun k => by
      dsimp [u]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow : ‖y‖ ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg y) hyr.le _
      gcongr
  have h_shift_eq : (∑' k : ℕ, α k * ((k : ℂ) * y ^ (k - 1))) =
      ∑' n : ℕ, (((n : ℂ) + 1) * α (n + 1)) * y ^ n := by
    rw [h_sum_y.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr fun n => ?_
    push_cast; ring
  have h_sum_shift : Summable (fun n : ℕ => (((n : ℂ) + 1) * α (n + 1)) * y ^ n) := by
    have h1 := (summable_nat_add_iff 1).2 h_sum_y
    refine h1.congr fun n => ?_
    simp only [Nat.add_sub_cancel]
    push_cast; ring
  rw [h_shift_eq] at h_deriv_g
  refine ⟨h_deriv_g, ?_⟩
  rw [h_deriv_g.deriv]
  exact h_sum_shift.hasSum

lemma hasDerivAt_u_map {y : ℂ} (hy : ‖y‖ < 1) :
    HasDerivAt u_map (-(1 / 3 : ℂ) * (u_map y)⁻¹ ^ 2) y := by
  have h1y_slit : 1 - y ∈ Complex.slitPlane := slitPlane_one_sub_of_norm_lt_one hy
  have h1y_nz : 1 - y ≠ 0 := Complex.slitPlane_ne_zero h1y_slit
  have h_sub : HasDerivAt (fun z : ℂ => 1 - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℂ)
  have h_log : HasDerivAt (fun z : ℂ => Complex.log (1 - z)) (-1 * (1 - y)⁻¹) y := by
    simpa [div_eq_mul_inv] using h_sub.clog h1y_slit
  have h_exp : HasDerivAt u_map (u_map y * ((1 / 3 : ℂ) * (-1 * (1 - y)⁻¹))) y := by
    unfold u_map
    simpa [mul_comm] using (h_log.const_mul (1 / 3 : ℂ)).cexp
  refine h_exp.congr_deriv ?_
  have hu_nz : u_map y ≠ 0 := by unfold u_map; exact Complex.exp_ne_zero _
  rw [← u_map_cube hy]
  field_simp [hu_nz]

end SectionF

end OEIS_A258900_H2

open Filter Topology in
theorem OMA.solution : OMA.R_oeis_a258900_R1.H2 := by
  intro C T hC0 hT0 hTd hCd
  obtain ⟨δ₀, A_cusp, hδ₀_pos, hA_an, hR_fac⟩ := OEIS_A258900_H2.R_cusp_factor_analytic
  obtain ⟨ε, hε_pos, hU_prop⟩ :=
    OEIS_A258900_H2.cusp_identity_on_U hC0 hT0 hTd hCd hδ₀_pos A_cusp hA_an hR_fac
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ Metric.ball (1 : ℂ) ε
  have hU_open : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
  let B_cusp : ℂ → ℂ := fun u => -(1 / 3 : ℂ) * (7 * A_cusp u + u * deriv A_cusp u)
  let H_cusp : ℂ → ℂ := fun u => -(1 / 3 : ℂ) * u * (4 * B_cusp u + u * deriv B_cusp u)
  have hB_an : AnalyticOnNhd ℂ B_cusp (Metric.ball 0 δ₀) := by
    have hA_d : AnalyticOnNhd ℂ (deriv A_cusp) (Metric.ball 0 δ₀) := hA_an.deriv
    intro u hu
    exact analyticAt_const.mul
      ((analyticAt_const.mul (hA_an u hu)).add (analyticAt_id.mul (hA_d u hu)))
  have hH_an : AnalyticOnNhd ℂ H_cusp (Metric.ball 0 δ₀) := by
    have hB_d : AnalyticOnNhd ℂ (deriv B_cusp) (Metric.ball 0 δ₀) := hB_an.deriv
    intro u hu
    exact (analyticAt_const.mul analyticAt_id).mul
      ((analyticAt_const.mul (hB_an u hu)).add (analyticAt_id.mul (hB_d u hu)))
  have hH_cont : ContinuousOn H_cusp (Metric.closedBall 0 (δ₀ / 2)) :=
    hH_an.continuousOn.mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (δ₀ / 2)).exists_bound_of_continuousOn hH_cont
  have h_deriv1 : ∀ y ∈ U,
      HasDerivAt (OEIS_A258900_H2.r_fun C)
        (OEIS_A258900_H2.u_map y ^ 4 * B_cusp (OEIS_A258900_H2.u_map y)) y := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy.1
    have hu_lt : ‖OEIS_A258900_H2.u_map y‖ < δ₀ / 2 := (hU_prop y hy).1
    have hu_ball : OEIS_A258900_H2.u_map y ∈ Metric.ball (0 : ℂ) δ₀ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero]; linarith
    have hu_nz : OEIS_A258900_H2.u_map y ≠ 0 := by
      unfold OEIS_A258900_H2.u_map; exact Complex.exp_ne_zero _
    have h_u := OEIS_A258900_H2.hasDerivAt_u_map hy1
    have h_A : HasDerivAt (fun z : ℂ => A_cusp (OEIS_A258900_H2.u_map z))
        (deriv A_cusp (OEIS_A258900_H2.u_map y) * (-(1 / 3 : ℂ) * (OEIS_A258900_H2.u_map y)⁻¹ ^ 2)) y :=
      (hA_an _ hu_ball).differentiableAt.hasDerivAt.comp y h_u
    have h_u7 : HasDerivAt (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 7)
        (7 * OEIS_A258900_H2.u_map y ^ 6 * (-(1 / 3 : ℂ) * (OEIS_A258900_H2.u_map y)⁻¹ ^ 2)) y :=
      ((hasDerivAt_pow 7 (OEIS_A258900_H2.u_map y)).comp y h_u).congr_deriv (by norm_num)
    have h_prod : HasDerivAt (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 7 * A_cusp (OEIS_A258900_H2.u_map z))
        (OEIS_A258900_H2.u_map y ^ 4 * B_cusp (OEIS_A258900_H2.u_map y)) y :=
      (h_u7.mul h_A).congr_deriv (by
        dsimp [B_cusp]
        field_simp [hu_nz]
        ring)
    have hev : OEIS_A258900_H2.r_fun C =ᶠ[𝓝 y]
        (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 7 * A_cusp (OEIS_A258900_H2.u_map z)) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact (hU_prop z hz).2
    exact h_prod.congr_of_eventuallyEq hev
  have h_deriv2 : ∀ y ∈ U,
      HasDerivAt (deriv (OEIS_A258900_H2.r_fun C)) (H_cusp (OEIS_A258900_H2.u_map y)) y := by
    intro y hy
    have hy1 : ‖y‖ < 1 := by simpa using hy.1
    have hu_lt : ‖OEIS_A258900_H2.u_map y‖ < δ₀ / 2 := (hU_prop y hy).1
    have hu_ball : OEIS_A258900_H2.u_map y ∈ Metric.ball (0 : ℂ) δ₀ := by
      rw [Metric.mem_ball, Complex.dist_eq, sub_zero]; linarith
    have hu_nz : OEIS_A258900_H2.u_map y ≠ 0 := by
      unfold OEIS_A258900_H2.u_map; exact Complex.exp_ne_zero _
    have h_u := OEIS_A258900_H2.hasDerivAt_u_map hy1
    have h_B : HasDerivAt (fun z : ℂ => B_cusp (OEIS_A258900_H2.u_map z))
        (deriv B_cusp (OEIS_A258900_H2.u_map y) * (-(1 / 3 : ℂ) * (OEIS_A258900_H2.u_map y)⁻¹ ^ 2)) y :=
      (hB_an _ hu_ball).differentiableAt.hasDerivAt.comp y h_u
    have h_u4 : HasDerivAt (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 4)
        (4 * OEIS_A258900_H2.u_map y ^ 3 * (-(1 / 3 : ℂ) * (OEIS_A258900_H2.u_map y)⁻¹ ^ 2)) y :=
      ((hasDerivAt_pow 4 (OEIS_A258900_H2.u_map y)).comp y h_u).congr_deriv (by norm_num)
    have h_prod : HasDerivAt (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 4 * B_cusp (OEIS_A258900_H2.u_map z))
        (H_cusp (OEIS_A258900_H2.u_map y)) y :=
      (h_u4.mul h_B).congr_deriv (by
        dsimp [H_cusp]
        field_simp [hu_nz]
        ring)
    have hev : deriv (OEIS_A258900_H2.r_fun C) =ᶠ[𝓝 y]
        (fun z : ℂ => OEIS_A258900_H2.u_map z ^ 4 * B_cusp (OEIS_A258900_H2.u_map z)) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact (h_deriv1 z hz).deriv
    exact h_prod.congr_of_eventuallyEq hev
  refine ⟨ε, hε_pos, M, fun z hz1 hzε => ?_⟩
  have hzU : z ∈ U := ⟨by simpa using hz1, by
    simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hzε⟩
  refine ⟨deriv (deriv (OEIS_A258900_H2.r_fun C)) z, ?_, ?_⟩
  · have h_step1 : ∀ y : ℂ, ‖y‖ < 1 →
        HasSum (fun n : ℕ => (((n : ℂ) + 1) * OEIS_A258900_H2.α_coeff C (n + 1)) * y ^ n)
          (deriv (OEIS_A258900_H2.r_fun C) y) := fun y hy =>
      (OEIS_A258900_H2.hasDerivAt_powerSeries_unitBall
        (fun w hw => OEIS_A258900_H2.r_fun_hasSum hC0 hT0 hTd hCd hw) hy).2
    have h_step2 := (OEIS_A258900_H2.hasDerivAt_powerSeries_unitBall h_step1 hz1).2
    refine h_step2.congr_fun fun n => ?_
    dsimp only [OEIS_A258900_H2.α_coeff, OEIS_A258900_H2.bin_real,
      OEIS_A258900_H2.R_val, OEIS_A258900_H2.d_val]
    push_cast
    ring
  · have hu_cl : OEIS_A258900_H2.u_map z ∈ Metric.closedBall (0 : ℂ) (δ₀ / 2) := by
      rw [Metric.mem_closedBall, Complex.dist_eq, sub_zero]
      exact (hU_prop z hzU).1.le
    rw [(h_deriv2 z hzU).deriv]
    exact hM _ hu_cl
