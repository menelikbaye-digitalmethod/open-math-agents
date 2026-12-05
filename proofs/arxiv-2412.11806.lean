import OMAStatements.S_arxiv_2412_11806

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_11806.main := by
  intro x α β C hα hx he
  let e := fun k : ℕ => x k - (α * k + β * Real.log k + C)
  let b := fun k : ℕ => β * Real.log k + C + e k
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => Real.sqrt k) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hk
  have hsi : Tendsto (fun k : ℕ => (Real.sqrt k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  have hlog : Tendsto (fun k : ℕ => Real.log k / Real.sqrt k) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).comp_tendsto
      hk).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h
  have hsmall : Tendsto (fun k : ℕ => b k / Real.sqrt k) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := β)).mul hlog).add
      ((tendsto_const_nhds (x := C)).mul hsi)).add (he.mul hsi)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun k => ?_
    dsimp [b, e]
    ring
  have hsmall' : Tendsto (fun k : ℕ => b k / k) atTop (𝓝 0) := by
    have h := hsmall.mul hsi
    simp only [mul_zero] at h
    refine h.congr fun k => ?_
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity),
      ← div_eq_mul_inv]
  have hnormal : Tendsto (fun k : ℕ => x k / k) atTop (𝓝 α) := by
    have h := (tendsto_const_nhds (x := α)).add hsmall'
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k h
    have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
    dsimp [b, e]
    field_simp
    <;> ring
  have hrest : Tendsto (fun k : ℕ => (b k / Real.sqrt k) ^ 2 / (x k / k)) atTop (𝓝 0) := by
    have h := (hsmall.pow 2).div hnormal hα
    norm_num at h
    exact h.congr fun _ => rfl
  have hlim := (hrest.sub he).div (tendsto_const_nhds (x := α ^ 2)) (pow_ne_zero 2 hα)
  simp only [sub_zero, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k h
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h)
  have hs0 : Real.sqrt k ≠ 0 := by positivity
  have hb : b k = x k - α * k := by dsimp [b, e]; ring
  simp only [Pi.div_apply]
  rw [div_pow, Real.sq_sqrt (by positivity), hb]
  field_simp [hα, hn, ne_of_gt (hx k)]
  <;> ring
