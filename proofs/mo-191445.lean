import OMAStatements.S_mo_191445

open OMA.S_mo_191445
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_191445.main := by
  intro p r L R ν hν hr hL hR hs
  have hmin : 0 < L-r := by linarith
  have hmax : 0 < L+r := by linarith
  have hrR : 0 ≤ (r/R)^p := pow_nonneg (div_nonneg hr.le (hr.le.trans hR)) _
  have lo : ∀ᵐ s ∂ν, (r/(L+r))^p ≤ (r/s)^p :=
    hs.mono fun s h => pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hr.le (hmin.trans_le h.1) h.2) _
  have hi : ∀ᵐ s ∂ν, (r/s)^p ≤ (r/(L-r))^p :=
    hs.mono fun s h => pow_le_pow_left₀ (div_nonneg hr.le (hmin.trans_le h.1).le) (div_le_div_of_nonneg_left hr.le hmin h.1) _
  have integ : Integrable (fun s : ℝ => (r/s)^p) ν := by
    apply (integrable_const ((r/(L-r))^p)).mono' (by fun_prop)
    filter_upwards [hi,hs] with x hx hx'
    rwa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (div_nonneg hr.le (hmin.trans_le hx'.1).le) _)]
  refine ⟨mul_le_mul_of_nonneg_left (by simpa using integral_mono_ae (integrable_const _) integ lo) hrR,
    mul_le_mul_of_nonneg_left (by simpa using integral_mono_ae integ (integrable_const _) hi) hrR, ?_⟩
  intro hc
  let c := r^p*(r/(L+r))^p
  have hcp : c ≠ 0 := by dsimp [c]; positivity
  have hh : IntegrableOn (fun s : ℝ => s*c) (Set.Ioi 1) := by
    apply hc.congr_fun _ measurableSet_Ioi
    intro s h
    have sn : s ≠ 0 := by have : 1 < s := h; linarith
    dsimp [c]
    rw [pow_succ,div_pow]; field_simp
  have hreg := hh.div_const c
  have hid : IntegrableOn (fun s : ℝ => s^((1:ℝ))) (Set.Ioi 1) := by
    simpa [IntegrableOn,Real.rpow_one,hcp] using hreg
  have := (integrableOn_Ioi_rpow_iff (by norm_num : (0:ℝ)<1)).1 hid
  linarith
