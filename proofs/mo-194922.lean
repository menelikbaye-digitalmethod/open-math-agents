import OMAStatements.S_mo_194922
import Mathlib
open Filter Topology
private theorem rem_limit : Tendsto (fun z : ℂ => Complex.Gamma z - z⁻¹) (𝓝[≠] 0) (𝓝 (- (Real.eulerMascheroniConstant : ℂ))) := by
 have ht : Tendsto (fun z : ℂ => z + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).add_const (1 : ℂ)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz
 have hs := Complex.hasDerivAt_Gamma_one.tendsto_slope.comp ht
 apply hs.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 have hz' : z ≠ 0 := hz
 simp only [Function.comp_def, slope, vsub_eq_sub, add_sub_cancel_right, smul_eq_mul, Complex.Gamma_one]
 rw [Complex.Gamma_add_one z hz']
 field_simp
 <;> ring
private theorem path_limit (x : ℝ) : Tendsto (fun h : ℝ => (Complex.Gamma ((x : ℂ) * (h : ℂ)^2 + Complex.I * h)).re) (𝓝[≠] 0) (𝓝 (x - Real.eulerMascheroniConstant)) := by
 let p : ℝ → ℂ := fun h => (x : ℂ) * (h : ℂ)^2 + Complex.I * h
 have hp0 (h : ℝ) (hh : h ≠ 0) : p h ≠ 0 := by
  intro he
  have he' := congrArg Complex.im he
  have : h = 0 := by simpa [p, ← Complex.ofReal_pow] using he'
  exact hh this
 have hp : Tendsto p (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous p := by dsimp [p]; fun_prop
    simpa [p] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh using hp0 h hh
 have hr := (Complex.continuous_re.tendsto _).comp (rem_limit.comp hp)
 have hi : Tendsto (fun h : ℝ => ((p h)⁻¹).re) (𝓝[≠] 0) (𝓝 x) := by
  have ht : Tendsto (fun h : ℝ => x / (x^2 * h^2 + 1)) (𝓝[≠] 0) (𝓝 x) := by
   have hc : Continuous (fun h : ℝ => x / (x^2 * h^2 + 1)) := by
    apply continuous_const.div (by fun_prop)
    intro h
    positivity
   simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  have hd : x^2 * h^2 + 1 ≠ 0 := by positivity
  have he : x * h^2 * (x * h^2) + h*h = h^2 * (x^2 * h^2 + 1) := by ring
  simp only [p, Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, zero_add, add_zero, one_mul]
  rw [he]
  field_simp
 have hh := hr.add hi
 simpa [p, Complex.sub_re, sub_add_cancel, sub_eq_add_neg, add_comm] using hh

theorem OMA.solution : type_of% @OMA.S_mo_194922.main := by
 constructor
 · have hp := path_limit 0
   have hn := hp.comp (show Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) from by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simpa using hh)
   have ht := (hp.add hn).div_const 2
   simpa [Complex.add_re, neg_mul, mul_neg] using ht
 · exact path_limit
