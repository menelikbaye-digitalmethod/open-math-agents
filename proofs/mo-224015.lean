import OMAStatements.S_mo_224015

open OMA.S_mo_224015

namespace Orchard

theorem coordinateApprox (a b : ℝ) (ha : 1 / 2 ≤ |a|) (N : ℕ) (hN : 0 < N) :
    ∃ (s : ℝ) (i j : ℤ), 0 < s ∧ s ≤ 2 * N ∧ i ≠ 0 ∧
      s * a = i ∧ |s * b - j| ≤ 1 / ((N : ℝ) + 1) := by
  have ha0 : 0 < |a| := by linarith
  obtain ⟨j, k, hk, hkN, happ⟩ :=
    Real.exists_int_int_abs_mul_sub_le (b / |a|) hN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  let s : ℝ := k / |a|
  have hs : 0 < s := div_pos hk' ha0
  have hsN : s ≤ 2 * N := by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by positivity) (sub_nonneg.mpr ha)]
  have he : |s * b - j| ≤ 1 / ((N : ℝ) + 1) := by
    convert happ using 2 <;> dsimp [s] <;> ring
  by_cases h : 0 ≤ a
  · refine ⟨s, k, j, hs, hsN, hk.ne', ?_, he⟩
    dsimp [s]; rw [abs_of_nonneg h]; field_simp [show a ≠ 0 by simpa [abs_of_nonneg h] using ha0.ne']
  · refine ⟨s, -k, j, hs, hsN, neg_ne_zero.mpr hk.ne', ?_, he⟩
    dsimp [s]; rw [abs_of_neg (lt_of_not_ge h)]
    push_cast; field_simp [ne_of_lt (lt_of_not_ge h)]

theorem latticeApprox (v : ℂ) (hv : ‖v‖ = 1) (N : ℕ) (hN : 0 < N) :
    ∃ (s : ℝ) (i j : ℤ), 0 < s ∧ s ≤ 2 * N ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      ‖(s : ℂ) * v - ((i : ℂ) + (j : ℂ) * Complex.I)‖ ≤ 1 / ((N : ℝ) + 1) := by
  have hnorm := Complex.norm_le_abs_re_add_abs_im v
  rw [hv] at hnorm
  have bound (s : ℝ) (i j : ℤ) :
      ‖(s : ℂ) * v - ((i : ℂ) + (j : ℂ) * Complex.I)‖ ≤
        |s * v.re - i| + |s * v.im - j| := by
    simpa [Complex.mul_re, Complex.mul_im] using
      Complex.norm_le_abs_re_add_abs_im ((s : ℂ) * v - ((i : ℂ) + (j : ℂ) * Complex.I))
  by_cases h : 1 / 2 ≤ |v.re|
  · obtain ⟨s,i,j,hs,hsN,hi,he,he'⟩ := coordinateApprox v.re v.im h N hN
    exact ⟨s,i,j,hs,hsN,Or.inl hi,(bound s i j).trans (by simpa [he] using he')⟩
  · obtain ⟨s,j,i,hs,hsN,hj,he,he'⟩ :=
      coordinateApprox v.im v.re (by linarith) N hN
    exact ⟨s,i,j,hs,hsN,Or.inr hj,(bound s i j).trans (by simpa [he] using he')⟩

end Orchard

namespace Orchard

theorem reach_diameter (z : ℂ) (θ : ℝ) : ‖arc z θ 1‖ ≤ 2 * ‖z‖ := by
  rw [arc, mul_one, norm_mul]
  have h := norm_sub_le (Complex.exp (Complex.I * (θ : ℂ))) (1 : ℂ)
  rw [Complex.norm_exp_I_mul_ofReal, norm_one] at h
  calc
    _ ≤ ‖z‖ * (1 + 1) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

theorem reach_length (z : ℂ) (θ : ℝ) :
    ‖arc z θ 1‖ ≤ ‖z * (Complex.I * (θ : ℂ))‖ := by
  simp only [arc, mul_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)

theorem deviation (z : ℂ) (θ t : ℝ) (hz : 0 < ‖z‖) (ht : 0 ≤ t)
    (hsmall : |θ| * t ≤ 1) :
    ‖arc z θ t - (t : ℂ) * (z * (Complex.I * (θ : ℂ)))‖ ≤
      (t * ‖z * (Complex.I * (θ : ℂ))‖) ^ 2 / ‖z‖ := by
  let arg : ℂ := Complex.I * ((θ * t : ℝ) : ℂ)
  have harg : ‖arg‖ = |θ| * t := by simp [arg, abs_of_nonneg ht]
  have hsmall' : ‖arg‖ ≤ 1 := harg ▸ hsmall
  have he : arc z θ t - (t : ℂ) * (z * (Complex.I * (θ : ℂ))) =
      z * (Complex.exp arg - 1 - arg) := by
    simp only [arc, arg, Complex.ofReal_mul]; ring
  rw [he, norm_mul]
  calc
    _ ≤ ‖z‖ * ‖arg‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hsmall') hz.le
    _ = _ := by
      simp only [harg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      field_simp [hz.ne']

end Orchard

theorem OMA.solution : type_of% @OMA.S_mo_224015.main := by
  intro r hr z θ visible
  let d := min r 1
  have hd : 0 < d := lt_min hr zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdr : d ≤ r := min_le_left _ _
  by_contra! hreach
  change 400 / d ^ 3 < ‖arc z θ 1‖ at hreach
  have hreach' := (div_lt_iff₀ (pow_pos hd 3)).mp hreach
  let w := z * (Complex.I * (θ : ℂ))
  have hdiam := Orchard.reach_diameter z θ
  have hlen : ‖arc z θ 1‖ ≤ ‖w‖ := Orchard.reach_length z θ
  have hradius : 200 < ‖z‖ * d ^ 3 := by
    nlinarith only [hreach',mul_le_mul_of_nonneg_right hdiam (pow_nonneg hd.le 3)]
  have hlength : 400 < ‖w‖ * d ^ 3 :=
    lt_of_lt_of_le hreach' (mul_le_mul_of_nonneg_right hlen (pow_nonneg hd.le 3))
  have hz : 0 < ‖z‖ := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hd.le 3)]
  have hw : 0 < ‖w‖ := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hd.le 3)]
  let N := ⌈4 / d⌉₊
  have hN0 : 0 < N := Nat.ceil_pos.mpr (div_pos (by norm_num) hd)
  have hNge : 4 / d ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < 4 / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNd : (N : ℝ) * d ≤ 5 := by
    have := (lt_div_iff₀ hd).mp (show (N : ℝ) - 1 < 4 / d by linarith)
    linarith
  let v : ℂ := w / (‖w‖ : ℝ)
  have hv : ‖v‖ = 1 := by simp [v, norm_div, abs_of_pos hw, hw.ne']
  obtain ⟨s,i,j,hs,hsN,hij,happrox⟩ := Orchard.latticeApprox v hv N hN0
  have hsd : s * d ≤ 10 := by
    linarith [mul_le_mul_of_nonneg_right hsN hd.le]
  have hd3 : d ^ 3 ≤ d := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1),
      mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd1)]
  have hsz : s ≤ ‖z‖ := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hsd, hradius, mul_le_mul_of_nonneg_left hd3 (norm_nonneg z)]

  have hsw : s ≤ ‖w‖ := by
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hsd, hlength, mul_le_mul_of_nonneg_left hd3 (norm_nonneg w)]

  let t := s / ‖w‖
  have ht : 0 < t := div_pos hs hw
  have ht1 : t ≤ 1 := (div_le_one hw).mpr hsw
  have hst : t * ‖w‖ = s := div_mul_cancel₀ _ hw.ne'
  have hwval : ‖w‖ = ‖z‖ * |θ| := by simp [w, norm_mul]
  have hsmall : |θ| * t ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hz).mp
    simp only [mul_one, one_mul]; rw [hwval] at hst; nlinarith only [hst,hsz]
  have hdev := Orchard.deviation z θ t hz ht.le hsmall
  change ‖arc z θ t - (t : ℂ) * w‖ ≤ (t * ‖w‖) ^ 2 / ‖z‖ at hdev
  have hlinear : (t : ℂ) * w = (s : ℂ) * v := by
    simp only [t, v, Complex.ofReal_div]; ring
  rw [hst,hlinear] at hdev
  have herr : s ^ 2 / ‖z‖ ≤ d / 2 := by
    apply (div_le_iff₀ hz).mpr
    have hsq := pow_le_pow_left₀ (mul_nonneg hs.le hd.le) hsd 2
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
    nlinarith only [hsq,hradius]
  have happ : 1 / ((N : ℝ) + 1) ≤ d / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)).mpr
    nlinarith [(div_le_iff₀ hd).mp hNge]
  have hvis := visible t ⟨ht.le, ht1⟩ i j hij
  have hdist := norm_sub_le_norm_sub_add_norm_sub (arc z θ t) ((s : ℂ) * v)
    ((i : ℂ) + (j : ℂ) * Complex.I)
  linarith [hdev.trans herr, happrox.trans happ]
