import OMAStatements.S_mo_143300
import Mathlib
open Complex Filter MeasureTheory
open scoped Topology Interval
open OMA.S_mo_143300
private noncomputable def s (x : ℝ) := Real.sqrt (x/2)
private noncomputable def c : ℂ := 1-I
private theorem cs : c ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [c] at this
private theorem slim : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))
private theorem rootpos {x : ℝ} (hx : 0 ≤ x) : root x = (s x : ℂ)*c := by simp [root,s,c,abs_of_nonneg hx,hx]
private theorem elim' : Tendsto (fun x => exp (-2*root x)) atTop (𝓝 0) := by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp (slim.const_mul_atTop (by norm_num : (0:ℝ)<2))).congr'
 filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
 simp [Complex.norm_exp,rootpos hx,c,Complex.mul_re]
private theorem asym : Tendsto (fun x => amp x / (s x : ℂ)) atTop (𝓝 (-c)) := by
 have hi : Tendsto (fun x => ((s x : ℂ)⁻¹)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp slim) : Tendsto (Complex.ofReal ∘ (fun r : ℝ => r⁻¹) ∘ s) atTop (𝓝 ((0:ℝ):ℂ)))
 have he := elim'
 have hq := ((tendsto_const_nhds (x := (1:ℂ))).add he).div ((tendsto_const_nhds (x := (1:ℂ))).sub he) (by norm_num)
 have hh := (tendsto_const_nhds (x := c^2)).div (hi.sub ((tendsto_const_nhds (x := c)).mul hq)) (by simpa using cs)
 have hlim : c^2 / (0 - c * ((1 + 0) / (1 - 0))) = -c := by field_simp [cs] <;> ring
 rw [hlim] at hh
 apply hh.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
 have hs : 0 < s x := Real.sqrt_pos.2 (by linarith)
 have hn : (s x : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
 have h2 : (s x : ℂ)^2 = (x:ℂ)/2 := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ x/2)
 have hc : c^2 = -2*I := by unfold c; rw [sub_sq]; norm_num [Complex.I_sq] <;> ring
 simp only [Pi.div_apply,amp,rootpos hx.le]
 generalize (1 + exp (-2 * ((s x : ℂ)*c))) / (1 - exp (-2 * ((s x : ℂ)*c))) = q
 have hh' : -I*(x:ℂ) = (s x : ℂ)^2*c^2 := by rw [h2,hc]; ring
 have hd : (s x : ℂ)⁻¹ - c*q = (1-(s x : ℂ)*c*q)/(s x : ℂ) := by field_simp <;> ring
 rw [hh',hd,div_div_eq_mul_div]; by_cases hz : 1-(s x : ℂ)*c*q = 0
 · simp [hz]
 · field_simp [hn,hz] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_143300.main := by
 intro t H
 obtain ⟨a,b,hint,hl,_⟩ := H
 let P := fun R : ℝ => ∫ x in (0:ℝ)..R, integrand t x
 let B := fun x : ℝ => amp x / (s x : ℂ) / (-c)
 have hB : Tendsto B atTop (𝓝 1) := by simpa [B,cs] using asym.div_const (-c)
 have hj : ContinuousAt (fun p : ℂ × ℝ => (p.1 * exp ((p.2*t : ℝ)*I)).re) (1,0) := by fun_prop
 have he := hj.eventually (eventually_gt_nhds (by norm_num : (1:ℝ)/2 < ((1:ℂ)*exp (((0:ℝ)*t:ℝ)*I)).re))
 rw [nhds_prod_eq, Filter.eventually_prod_iff] at he
 obtain ⟨U,hU,V,hV,hUV⟩ := he
 obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
 let D := d/2
 have hD : 0<D := by dsimp [D]; linarith
 have hc : 0 < ‖c‖ := norm_pos_iff.mpr cs
 have hsmall : Tendsto (fun R => P (R+D)-P R) atTop (𝓝 0) := by simpa using (hl.comp (tendsto_atTop_add_const_right atTop D tendsto_id)).sub hl
 have hnorm := (tendsto_zero_iff_norm_tendsto_zero.mp hsmall).eventually (eventually_lt_nhds (mul_pos hD hc))
 obtain ⟨R,hR⟩ := eventually_atTop.1 ((hB.eventually hU).and ((slim.eventually (eventually_ge_atTop 2)).and hnorm))
 let k := exp (-((R*t:ℝ):ℂ)*I) / (-c)
 have hk : ‖k‖ = 1/‖c‖ := by simp [k,Complex.norm_exp,Complex.mul_re]
 have hi := (hint R).symm.trans (hint (R+D))
 have hki := hi.const_mul k
 have hrei : IntervalIntegrable (fun x => Complex.reCLM (k * integrand t x)) volume R (R+D) := ⟨hki.1.re,hki.2.re⟩
 have hm := intervalIntegral.integral_mono_on (show R ≤ R+D by linarith) (intervalIntegrable_const (c := (1:ℝ))) hrei (fun x hx => show 1 ≤ (k*integrand t x).re from by
   have hu : V (x-R) := by
     apply hdV
     rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hx.1])]
     dsimp [D] at hx
     linarith [hx.2]
   have hv : 1/2 < (B x * exp ((((x-R)*t:ℝ):ℂ)*I)).re := hUV (hR x hx.1).1 hu
   have hs := (hR x hx.1).2.1
   have hn : (s x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s x ≠ 0)
   have harg : ((((x-R)*t:ℝ):ℂ)*I) = -((R*t:ℝ):ℂ)*I + ((x*t:ℝ):ℂ)*I := by push_cast <;> ring
   have eq : k*integrand t x = (s x : ℂ)*(B x * exp (((x-R)*t:ℝ)*I)) := by
     rw [harg,Complex.exp_add]; dsimp [k,integrand,B]; field_simp [hn,cs] <;> ring
   rw [eq,Complex.mul_re]; simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; nlinarith [mul_nonneg (by linarith : 0 ≤ s x - 2) (show 0 ≤ (B x * exp ((((x-R)*t:ℝ):ℂ)*I)).re by linarith)])
 rw [Complex.reCLM.intervalIntegral_comp_comm hki,intervalIntegral.integral_const_mul] at hm
 have heq : (∫ x in R..R+D, integrand t x) = P (R+D)-P R := by dsimp [P]; linear_combination intervalIntegral.integral_add_adjacent_intervals (hint R) hi
 have hmD : D ≤ (k * (P (R+D)-P R)).re := by simpa [heq] using hm
 have hh := Complex.re_le_norm (k*(P (R+D)-P R))
 rw [norm_mul,hk,one_div,inv_mul_eq_div] at hh
 exact (not_lt_of_ge (hmD.trans hh)) ((div_lt_iff₀ hc).2 (hR R le_rfl).2.2)
