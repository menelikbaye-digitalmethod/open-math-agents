import OMAStatements.S_mo_436772
import Mathlib

open OMA.S_mo_436772

private lemma norm_weierstrassE2_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassE2 u - 1‖ ≤ 11 * ‖u‖ ^ 3 := by
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  set x : ℂ := u + u ^ 2 / 2
  have hx_le : ‖x‖ ≤ 5 / 4 * ‖u‖ := by
    calc
      ‖x‖ = ‖u + u ^ 2 / 2‖ := rfl
      _ ≤ ‖u‖ + ‖u ^ 2 / 2‖ := norm_add_le _ _
      _ = ‖u‖ + ‖u‖ ^ 2 / 2 := by simp [norm_pow]
      _ ≤ 5 / 4 * ‖u‖ := by nlinarith
  have hx1 : ‖x‖ ≤ 1 := by linarith
  have hexp : Real.exp ‖x‖ ≤ 3 := by
    have h1 : Real.exp ‖x‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hexp_err : ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
    rw [← hsum]
    exact Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
  have hsplit : weierstrassE2 u - 1 =
      (1 - u) * (Complex.exp x - (1 + x + x ^ 2 / 2)) +
      u ^ 3 * (-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2) := by
    unfold weierstrassE2
    change (1 - u) * Complex.exp x - 1 = _
    have hpoly : (1 - u) * (1 + x + x ^ 2 / 2) - 1 =
        u ^ 3 * (-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2) := by
      dsimp [x]
      ring
    linear_combination hpoly
  have h1u : ‖(1 : ℂ) - u‖ ≤ 3 / 2 := by
    calc
      ‖(1 : ℂ) - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ := by simp
      _ ≤ 3 / 2 := by linarith
  have hrem : ‖-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2‖ ≤ 1 := by
    have hA : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hB : ‖(3 / 8 : ℂ) * u‖ = 3 / 8 * ‖u‖ := by
      rw [norm_mul]
      norm_num
    have hC : ‖(1 / 8 : ℂ) * u ^ 2‖ = 1 / 8 * ‖u‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      norm_num
    calc
      ‖-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2‖
          ≤ ‖-(1 / 2 : ℂ) - 3 / 8 * u‖ + ‖(1 / 8 : ℂ) * u ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖-(1 / 2 : ℂ)‖ + ‖(3 / 8 : ℂ) * u‖ + ‖(1 / 8 : ℂ) * u ^ 2‖ := by
            linarith [norm_sub_le (-(1 / 2 : ℂ)) ((3 / 8 : ℂ) * u)]
      _ = 1 / 2 + 3 / 8 * ‖u‖ + 1 / 8 * ‖u‖ ^ 2 := by rw [hA, hB, hC]
      _ ≤ 1 := by nlinarith
  have hx3 : ‖x‖ ^ 3 ≤ (5 / 4 * ‖u‖) ^ 3 := by
    exact pow_le_pow_left₀ (norm_nonneg x) hx_le 3
  calc
    ‖weierstrassE2 u - 1‖
        ≤ ‖(1 - u) * (Complex.exp x - (1 + x + x ^ 2 / 2))‖ +
          ‖u ^ 3 * (-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2)‖ := by
            rw [hsplit]
            exact norm_add_le _ _
    _ = ‖1 - u‖ * ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ +
          ‖u‖ ^ 3 * ‖-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2‖ := by
            simp [norm_pow]
    _ ≤ (3 / 2) * (‖x‖ ^ 3 * Real.exp ‖x‖) + ‖u‖ ^ 3 * 1 := by
            have hterm1 : ‖1 - u‖ * ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤
                (3 / 2) * (‖x‖ ^ 3 * Real.exp ‖x‖) := by
              exact mul_le_mul h1u hexp_err (norm_nonneg _) (by positivity)
            have hterm2 : ‖u‖ ^ 3 * ‖-(1 / 2 : ℂ) - 3 / 8 * u - 1 / 8 * u ^ 2‖ ≤ ‖u‖ ^ 3 * 1 := by
              exact mul_le_mul_of_nonneg_left hrem (by positivity)
            linarith
    _ ≤ (3 / 2) * ((5 / 4 * ‖u‖) ^ 3 * 3) + ‖u‖ ^ 3 * 1 := by
            have hmul : ‖x‖ ^ 3 * Real.exp ‖x‖ ≤ (5 / 4 * ‖u‖) ^ 3 * 3 := by
              exact mul_le_mul hx3 hexp (Real.exp_nonneg _) (by positivity)
            linarith
    _ ≤ 11 * ‖u‖ ^ 3 := by
            have hu3 : 0 ≤ ‖u‖ ^ 3 := by positivity
            linarith

private lemma eventually_norm_inv_lt {ι : Type*} {w : ι → ℂ}
    (hw3 : Summable (fun i => ‖w i‖⁻¹ ^ 3)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in Filter.cofinite, ‖w i‖⁻¹ < ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hw3 (ε ^ 3) (by positivity)
  rw [Filter.eventually_cofinite]
  refine s.finite_toSet.subset ?_
  intro i hi
  by_contra his
  have hdisj : Disjoint ({i} : Finset ι) s := Finset.disjoint_singleton_left.mpr his
  have hlt := hs {i} hdisj
  simp only [Finset.sum_singleton, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖w i‖⁻¹ ^ 3)]
    at hlt
  have hle : ε ≤ ‖w i‖⁻¹ := not_lt.mp hi
  have hpow : ε ^ 3 ≤ ‖w i‖⁻¹ ^ 3 := pow_le_pow_left₀ hε.le hle 3
  linarith

private lemma summable_norm_weierstrassE2_sub_one {ι : Type*} {w : ι → ℂ}
    (hw3 : Summable (fun i => ‖w i‖⁻¹ ^ 3)) (z : ℂ) :
    Summable (fun i => ‖weierstrassE2 (z / w i) - 1‖) := by
  have hev : ∀ᶠ i in Filter.cofinite, ‖z / w i‖ ≤ 1 / 2 := by
    by_cases hz : z = 0
    · filter_upwards with i
      simp [hz]
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      filter_upwards [eventually_norm_inv_lt hw3 (by positivity : 0 < 1 / (2 * ‖z‖))] with i hi
      rw [norm_div, div_eq_mul_inv]
      have h1 : ‖z‖ * ‖w i‖⁻¹ < ‖z‖ * (1 / (2 * ‖z‖)) :=
        mul_lt_mul_of_pos_left hi hzpos
      have h2 : ‖z‖ * (1 / (2 * ‖z‖)) = 1 / 2 := by field_simp [hzpos.ne']
      linarith
  have hdom : Summable (fun i => (11 * ‖z‖ ^ 3) * (‖w i‖⁻¹ ^ 3)) :=
    hw3.mul_left (11 * ‖z‖ ^ 3)
  refine Summable.of_norm_bounded_eventually hdom ?_
  filter_upwards [hev] with i hi
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖weierstrassE2 (z / w i) - 1‖ ≤ 11 * ‖z / w i‖ ^ 3 := norm_weierstrassE2_sub_one_le hi
    _ = (11 * ‖z‖ ^ 3) * (‖w i‖⁻¹ ^ 3) := by
      rw [norm_div, div_eq_mul_inv, mul_pow]
      ring

private lemma multipliable_weierstrassE2 {ι : Type*} {w : ι → ℂ}
    (hw3 : Summable (fun i => ‖w i‖⁻¹ ^ 3)) (z : ℂ) :
    Multipliable (fun i => weierstrassE2 (z / w i)) := by
  have h := multipliable_one_add_of_summable (summable_norm_weierstrassE2_sub_one hw3 z)
  simpa using h

private lemma weierstrassE2_shift_factor {z p w : ℂ} (hw : w ≠ 0) (hwp : w + p ≠ 0) :
    weierstrassE2 ((z - p) / w) =
      weierstrassE2 (-p / w) *
        Complex.exp ((1 / (2 * w ^ 2) - 1 / (2 * (w + p) ^ 2)) * z ^ 2 +
          (1 / w - p / w ^ 2 - 1 / (w + p)) * z) *
        weierstrassE2 (z / (w + p)) := by
  unfold weierstrassE2
  have hlin : (1 - (z - p) / w) = (1 - -p / w) * (1 - z / (w + p)) := by
    field_simp [hw, hwp]
    ring
  have hexp :
      (z - p) / w + ((z - p) / w) ^ 2 / 2 =
        (-p / w + (-p / w) ^ 2 / 2) +
          ((1 / (2 * w ^ 2) - 1 / (2 * (w + p) ^ 2)) * z ^ 2 +
            (1 / w - p / w ^ 2 - 1 / (w + p)) * z) +
          (z / (w + p) + (z / (w + p)) ^ 2 / 2) := by
    field_simp [hw, hwp]
    ring
  rw [hlin, hexp, Complex.exp_add, Complex.exp_add]
  ring

private lemma weierstrassE2_neg_p_factor {z p : ℂ} (hp : p ≠ 0) :
    weierstrassE2 ((z - p) / (-p)) =
      z * (Complex.exp (3 / 2) / p) * Complex.exp (z ^ 2 / (2 * p ^ 2) - 2 * z / p) := by
  unfold weierstrassE2
  have hlin : 1 - (z - p) / (-p) = z / p := by
    field_simp [hp]
    ring
  have hexp : (z - p) / (-p) + ((z - p) / (-p)) ^ 2 / 2 =
      (3 / 2 : ℂ) + (z ^ 2 / (2 * p ^ 2) - 2 * z / p) := by
    field_simp [hp]
    ring
  rw [hlin, hexp, Complex.exp_add]
  ring

private lemma sub_eq_mul_weierstrassE2 {z p : ℂ} (hp : p ≠ 0) :
    z - p = (-p) * Complex.exp (-(z ^ 2 / (2 * p ^ 2) + z / p)) * weierstrassE2 (z / p) := by
  unfold weierstrassE2
  have hlin : z - p = (-p) * (1 - z / p) := by
    field_simp [hp]
    ring
  have hexp : -(z ^ 2 / (2 * p ^ 2) + z / p) + (z / p + (z / p) ^ 2 / 2) = 0 := by
    field_simp [hp]
    ring
  calc
    z - p = (-p) * (1 - z / p) * 1 := by rw [hlin, mul_one]
    _ = (-p) * (1 - z / p) * Complex.exp (-(z ^ 2 / (2 * p ^ 2) + z / p) +
          (z / p + (z / p) ^ 2 / 2)) := by rw [hexp, Complex.exp_zero]
    _ = (-p) * Complex.exp (-(z ^ 2 / (2 * p ^ 2) + z / p)) *
          ((1 - z / p) * Complex.exp (z / p + (z / p) ^ 2 / 2)) := by
          rw [Complex.exp_add]
          ring

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_436772.main := by
  intro ι w m a b c p hw0 hw3 hp
  dsimp only
  set S : Set ι := {i | w i = -p}
  have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hS_fin : S.Finite := by
    have hev := eventually_norm_inv_lt hw3 (inv_pos.mpr hp_norm_pos)
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset ?_
    intro i hi
    show ¬ (‖w i‖⁻¹ < ‖p‖⁻¹)
    have hwi : w i = -p := hi
    rw [hwi, norm_neg]
    exact lt_irrefl _
  have hw3_compl : Summable (fun i : {i : ι // w i ≠ -p} => ‖w i.1‖⁻¹ ^ 3) :=
    hw3.subtype {i : ι | w i ≠ -p}
  have hev_half : ∀ᶠ i : {i : ι // w i ≠ -p} in Filter.cofinite,
      ‖p‖ ≤ ‖w i.1‖ / 2 := by
    have hev := eventually_norm_inv_lt hw3_compl (by positivity : 0 < 1 / (2 * ‖p‖))
    filter_upwards [hev] with i hi
    have hwi_pos : 0 < ‖w i.1‖ := norm_pos_iff.mpr (hw0 i.1)
    have h1 : 2 * ‖p‖ < ‖w i.1‖ := by
      have hmul := mul_lt_mul_of_pos_left hi (by positivity : 0 < 2 * ‖p‖ * ‖w i.1‖)
      have hl : 2 * ‖p‖ * ‖w i.1‖ * ‖w i.1‖⁻¹ = 2 * ‖p‖ := by field_simp [hwi_pos.ne']
      have hr : 2 * ‖p‖ * ‖w i.1‖ * (1 / (2 * ‖p‖)) = ‖w i.1‖ := by field_simp [hp_norm_pos.ne']
      linarith
    linarith
  have hev_wp_ge : ∀ᶠ i : {i : ι // w i ≠ -p} in Filter.cofinite,
      ‖w i.1‖ / 2 ≤ ‖w i.1 + p‖ := by
    filter_upwards [hev_half] with i hi
    have htri : ‖w i.1‖ - ‖p‖ ≤ ‖w i.1 + p‖ := by
      have h := norm_sub_le (w i.1 + p) p
      simp only [add_sub_cancel_right] at h
      linarith
    linarith
  have hs_summable : Summable (fun i : {i : ι // w i ≠ -p} =>
      1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) := by
    refine Summable.of_norm_bounded_eventually (hw3_compl.mul_left (6 * ‖p‖)) ?_
    filter_upwards [hev_half, hev_wp_ge] with i hhalf hwp
    have hwi : w i.1 ≠ 0 := hw0 i.1
    have hwi_p : w i.1 + p ≠ 0 := by
      intro h
      exact i.2 (eq_neg_of_add_eq_zero_left h)
    have hwi_pos : 0 < ‖w i.1‖ := norm_pos_iff.mpr hwi
    have hwp_pos : 0 < ‖w i.1 + p‖ := norm_pos_iff.mpr hwi_p
    have halg : 1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2) =
        (2 * w i.1 * p + p ^ 2) / (2 * w i.1 ^ 2 * (w i.1 + p) ^ 2) := by
      field_simp [hwi, hwi_p]
      ring
    rw [halg, norm_div]
    have hnum : ‖2 * w i.1 * p + p ^ 2‖ ≤ 3 * ‖p‖ * ‖w i.1‖ := by
      calc
        ‖2 * w i.1 * p + p ^ 2‖ ≤ ‖2 * w i.1 * p‖ + ‖p ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖w i.1‖ * ‖p‖ + ‖p‖ ^ 2 := by simp [norm_pow]
        _ ≤ 3 * ‖p‖ * ‖w i.1‖ := by nlinarith
    have hden_eq : ‖2 * w i.1 ^ 2 * (w i.1 + p) ^ 2‖ = 2 * ‖w i.1‖ ^ 2 * ‖w i.1 + p‖ ^ 2 := by
      simp [norm_pow]
    have hden_ge : ‖w i.1‖ ^ 4 / 2 ≤ 2 * ‖w i.1‖ ^ 2 * ‖w i.1 + p‖ ^ 2 := by
      have hsq : (‖w i.1‖ / 2) ^ 2 ≤ ‖w i.1 + p‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hwp 2
      nlinarith [sq_nonneg ‖w i.1‖]
    rw [hden_eq]
    calc
      ‖2 * w i.1 * p + p ^ 2‖ / (2 * ‖w i.1‖ ^ 2 * ‖w i.1 + p‖ ^ 2)
          ≤ (3 * ‖p‖ * ‖w i.1‖) / (‖w i.1‖ ^ 4 / 2) := by
            exact div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      _ = 6 * ‖p‖ * (‖w i.1‖⁻¹ ^ 3) := by
            field_simp [hwi_pos.ne']
            ring
  have ht_summable : Summable (fun i : {i : ι // w i ≠ -p} =>
      1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) := by
    refine Summable.of_norm_bounded_eventually (hw3_compl.mul_left (2 * ‖p‖ ^ 2)) ?_
    filter_upwards [hev_wp_ge] with i hwp
    have hwi : w i.1 ≠ 0 := hw0 i.1
    have hwi_p : w i.1 + p ≠ 0 := by
      intro h
      exact i.2 (eq_neg_of_add_eq_zero_left h)
    have hwi_pos : 0 < ‖w i.1‖ := norm_pos_iff.mpr hwi
    have hwp_pos : 0 < ‖w i.1 + p‖ := norm_pos_iff.mpr hwi_p
    have halg : 1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p) =
        -(p ^ 2) / (w i.1 ^ 2 * (w i.1 + p)) := by
      field_simp [hwi, hwi_p]
      ring
    rw [halg, norm_div, norm_neg, norm_pow, norm_mul, norm_pow]
    have hden_ge : ‖w i.1‖ ^ 3 / 2 ≤ ‖w i.1‖ ^ 2 * ‖w i.1 + p‖ := by
      nlinarith [sq_nonneg ‖w i.1‖]
    calc
      ‖p‖ ^ 2 / (‖w i.1‖ ^ 2 * ‖w i.1 + p‖)
          ≤ ‖p‖ ^ 2 / (‖w i.1‖ ^ 3 / 2) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 2 * ‖p‖ ^ 2 * (‖w i.1‖⁻¹ ^ 3) := by
            field_simp [hwi_pos.ne']
  have hE2_negp_sum : Summable (fun i : {i : ι // w i ≠ -p} =>
      ‖weierstrassE2 (-p / w i.1) - 1‖) :=
    summable_norm_weierstrassE2_sub_one hw3_compl (-p)
  have hE2_negp_mult : Multipliable (fun i : {i : ι // w i ≠ -p} =>
      weierstrassE2 (-p / w i.1)) :=
    multipliable_weierstrassE2 hw3_compl (-p)
  have hE2_negp_ne_zero : ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1) ≠ 0 := by
    have hne : ∀ i : {i : ι // w i ≠ -p}, 1 + (weierstrassE2 (-p / w i.1) - 1) ≠ 0 := by
      intro i
      rw [add_sub_cancel]
      unfold weierstrassE2
      refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
      intro h1
      have hwi : w i.1 ≠ 0 := hw0 i.1
      have h2 : w i.1 + p = 0 := by
        have h3 : 1 - -p / w i.1 = (w i.1 + p) / w i.1 := by
          field_simp [hwi]
          ring
        rw [h3, div_eq_zero_iff] at h1
        exact h1.resolve_right hwi
      exact i.2 (eq_neg_of_add_eq_zero_left h2)
    have hnz := tprod_one_add_ne_zero_of_summable hne hE2_negp_sum
    simpa using hnz
  have hw3_shift : Summable (fun i : {i : ι // w i ≠ -p} => ‖w i.1 + p‖⁻¹ ^ 3) := by
    refine Summable.of_norm_bounded_eventually (hw3_compl.mul_left 8) ?_
    filter_upwards [hev_wp_ge] with i hwp
    have hwi_pos : 0 < ‖w i.1‖ := norm_pos_iff.mpr (hw0 i.1)
    have hwp_pos : 0 < ‖w i.1 + p‖ := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : ‖w i.1 + p‖⁻¹ ≤ 2 * ‖w i.1‖⁻¹ := by
      have h1 : ‖w i.1 + p‖⁻¹ ≤ (‖w i.1‖ / 2)⁻¹ :=
        inv_anti₀ (by positivity) hwp
      calc
        ‖w i.1 + p‖⁻¹ ≤ (‖w i.1‖ / 2)⁻¹ := h1
        _ = 2 * ‖w i.1‖⁻¹ := by field_simp [hwi_pos.ne']
    calc
      ‖w i.1 + p‖⁻¹ ^ 3 ≤ (2 * ‖w i.1‖⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      _ = 8 * (‖w i.1‖⁻¹ ^ 3) := by ring
  set k : ℕ := Nat.card S
  set s_sum : ℂ := ∑' i : {i : ι // w i ≠ -p}, (1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2))
  set t_sum : ℂ := ∑' i : {i : ι // w i ≠ -p}, (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p))
  set s : ℂ := a - (m : ℂ) / (2 * p ^ 2) + (k : ℂ) / (2 * p ^ 2) + s_sum
  set t : ℂ := (b - 2 * a * p) - (m : ℂ) / p - 2 * (k : ℂ) / p + t_sum
  set expU : ℂ :=
    Complex.exp (a * p ^ 2 - b * p + c) * (-p) ^ m * (Complex.exp (3 / 2) / p) ^ k *
      ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)
  have hexpU_ne : expU ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) ?_) hE2_negp_ne_zero
    · exact pow_ne_zero m (neg_ne_zero.mpr hp)
    · exact pow_ne_zero k (div_ne_zero (Complex.exp_ne_zero _) hp)
  refine ⟨hS_fin, hs_summable, ht_summable, hE2_negp_mult, Complex.log expU,
    Complex.exp_log hexpU_ne, ?_⟩
  intro z
  have hmult_all : Multipliable (fun i : ι => weierstrassE2 ((z - p) / w i)) :=
    multipliable_weierstrassE2 hw3 (z - p)
  have : Fintype S := hS_fin.fintype
  have hmult_S : Multipliable (fun i : S => weierstrassE2 ((z - p) / w i.1)) :=
    (hasProd_fintype _).multipliable
  have hmult_Sc : Multipliable (fun i : ↥Sᶜ => weierstrassE2 ((z - p) / w i.1)) :=
    multipliable_weierstrassE2 (hw3.subtype Sᶜ) (z - p)
  have hprod_split :
      ∏' i : ι, weierstrassE2 ((z - p) / w i) =
        (∏' i : S, weierstrassE2 ((z - p) / w i.1)) *
        (∏' i : {i : ι // w i ≠ -p}, weierstrassE2 ((z - p) / w i.1)) :=
    (Multipliable.tprod_mul_tprod_compl hmult_S hmult_Sc).symm
  have hprod_S :
      ∏' i : S, weierstrassE2 ((z - p) / w i.1) =
        z ^ k * (Complex.exp (3 / 2) / p) ^ k *
          Complex.exp ((k : ℂ) / (2 * p ^ 2) * z ^ 2 - 2 * (k : ℂ) / p * z) := by
    rw [tprod_fintype]
    have hconst : ∀ i : S, weierstrassE2 ((z - p) / w i.1) =
        z * (Complex.exp (3 / 2) / p) * Complex.exp (z ^ 2 / (2 * p ^ 2) - 2 * z / p) := by
      intro i
      have hwi : w i.1 = -p := i.2
      rw [hwi]
      exact weierstrassE2_neg_p_factor hp
    simp_rw [hconst, Finset.prod_const, Finset.card_univ]
    have hcard : Fintype.card S = k := (Nat.card_eq_fintype_card).symm
    rw [hcard, mul_pow, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    congr 1
    ring
  have hmult_shift : Multipliable (fun i : {i : ι // w i ≠ -p} =>
      weierstrassE2 (z / (w i.1 + p))) :=
    multipliable_weierstrassE2 hw3_shift z
  have hsum_exp : HasSum (fun i : {i : ι // w i ≠ -p} =>
      (1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) * z ^ 2 +
        (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) * z)
      (s_sum * z ^ 2 + t_sum * z) :=
    (hs_summable.hasSum.mul_right (z ^ 2)).add (ht_summable.hasSum.mul_right z)
  have hprod_exp : HasProd (fun i : {i : ι // w i ≠ -p} =>
      Complex.exp ((1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) * z ^ 2 +
        (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) * z))
      (Complex.exp (s_sum * z ^ 2 + t_sum * z)) :=
    hsum_exp.cexp
  have hmult_exp : Multipliable (fun i : {i : ι // w i ≠ -p} =>
      Complex.exp ((1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) * z ^ 2 +
        (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) * z)) :=
    hprod_exp.multipliable
  have hprod_Sc :
      ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 ((z - p) / w i.1) =
        (∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)) *
        Complex.exp (s_sum * z ^ 2 + t_sum * z) *
        (∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p))) := by
    have hfun : (fun i : {i : ι // w i ≠ -p} => weierstrassE2 ((z - p) / w i.1)) =
        (fun i : {i : ι // w i ≠ -p} =>
          (weierstrassE2 (-p / w i.1) *
            Complex.exp ((1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) * z ^ 2 +
              (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) * z)) *
          weierstrassE2 (z / (w i.1 + p))) := by
      funext i
      exact weierstrassE2_shift_factor (hw0 i.1) (fun h => i.2 (eq_neg_of_add_eq_zero_left h))
    rw [hfun, (hE2_negp_mult.mul hmult_exp).tprod_mul hmult_shift,
      hE2_negp_mult.tprod_mul hmult_exp, hprod_exp.tprod_eq]
  have hzm : (z - p) ^ m =
      (-p) ^ m * Complex.exp (-((m : ℂ) / (2 * p ^ 2) * z ^ 2 + (m : ℂ) / p * z)) *
        weierstrassE2 (z / p) ^ m := by
    rw [sub_eq_mul_weierstrassE2 hp, mul_pow, mul_pow, ← Complex.exp_nat_mul]
    congr 1
    congr 1
    congr 1
    ring
  rw [hprod_split, hprod_S, hprod_Sc, hzm]
  have hexp_u : Complex.exp (s * z ^ 2 + t * z + Complex.log expU) =
      Complex.exp (s * z ^ 2 + t * z) * expU := by
    rw [Complex.exp_add, Complex.exp_log hexpU_ne]
  rw [hexp_u]
  dsimp only [expU]
  have hexp_comb :
      Complex.exp (-((m : ℂ) / (2 * p ^ 2) * z ^ 2 + (m : ℂ) / p * z)) *
        Complex.exp (a * (z - p) ^ 2 + b * (z - p) + c) *
        Complex.exp ((k : ℂ) / (2 * p ^ 2) * z ^ 2 - 2 * (k : ℂ) / p * z) *
        Complex.exp (s_sum * z ^ 2 + t_sum * z) =
      Complex.exp (s * z ^ 2 + t * z) * Complex.exp (a * p ^ 2 - b * p + c) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [s, t]
    ring
  calc
    ((-p) ^ m * Complex.exp (-((m : ℂ) / (2 * p ^ 2) * z ^ 2 + (m : ℂ) / p * z)) *
        weierstrassE2 (z / p) ^ m) *
      Complex.exp (a * (z - p) ^ 2 + b * (z - p) + c) *
      (z ^ k * (Complex.exp (3 / 2) / p) ^ k *
        Complex.exp ((k : ℂ) / (2 * p ^ 2) * z ^ 2 - 2 * (k : ℂ) / p * z) *
        ((∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)) *
          Complex.exp (s_sum * z ^ 2 + t_sum * z) *
          ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p))))
      = z ^ k *
          (Complex.exp (-((m : ℂ) / (2 * p ^ 2) * z ^ 2 + (m : ℂ) / p * z)) *
            Complex.exp (a * (z - p) ^ 2 + b * (z - p) + c) *
            Complex.exp ((k : ℂ) / (2 * p ^ 2) * z ^ 2 - 2 * (k : ℂ) / p * z) *
            Complex.exp (s_sum * z ^ 2 + t_sum * z)) *
          (-p) ^ m * (Complex.exp (3 / 2) / p) ^ k *
          (∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)) *
          weierstrassE2 (z / p) ^ m *
          ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p)) := by ring
    _ = z ^ k * (Complex.exp (s * z ^ 2 + t * z) * Complex.exp (a * p ^ 2 - b * p + c)) *
          (-p) ^ m * (Complex.exp (3 / 2) / p) ^ k *
          (∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)) *
          weierstrassE2 (z / p) ^ m *
          ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p)) := by rw [hexp_comb]
    _ = z ^ k *
          (Complex.exp (s * z ^ 2 + t * z) *
            (Complex.exp (a * p ^ 2 - b * p + c) * (-p) ^ m * (Complex.exp (3 / 2) / p) ^ k *
              ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1))) *
          weierstrassE2 (z / p) ^ m *
          ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p)) := by ring
