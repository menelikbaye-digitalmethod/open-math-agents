import OMAStatements.S_mo_446665
import Mathlib
open MeasureTheory Filter Set Topology Real OMA.S_mo_446665
private lemma gaussInt : Integrable (fun y : ℝ => exp (-y^2/2)) := by
 convert integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2) using 1 <;> congr 1 <;> ext y <;> congr 1 <;> ring
private lemma bounds (x : ℝ) (hx : 1 ≤ x) : exp (-(x+1)^2/2) ≤ ∫ y in Ioi x, exp (-y^2/2) := by
 calc
  _ = ∫ _ : ℝ in Ioc x (x+1), exp (-(x+1)^2/2) := by simp
  _ ≤ ∫ y in Ioc x (x+1), exp (-y^2/2) := by
   apply setIntegral_mono_on _ gaussInt.integrableOn measurableSet_Ioc
   · intro y hy; apply exp_le_exp.mpr; nlinarith [hy.1,hy.2,mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ x+1+y by linarith [hy.1])]
   · exact integrableOn_const (by simp)
  _ ≤ _ := setIntegral_mono_set gaussInt.integrableOn (ae_of_all _ fun _ => (exp_pos _).le) (Filter.Eventually.of_forall fun _ h => h.1)
private lemma upper (x : ℝ) (hx : 1 ≤ x) : (∫ y in Ioi x, exp (-y^2/2)) ≤ exp (-x^2/2) := by
 calc
  _ ≤ ∫ y in Ioi x, exp (-x^2/2+x)*exp (-y) := by
   apply setIntegral_mono_on gaussInt.integrableOn ((integrableOn_exp_neg_Ioi x).const_mul _) measurableSet_Ioi
   intro y hy; rw [← exp_add, exp_le_exp]; have hh : x ≤ y := le_of_lt hy
   nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ y+x-2 by linarith)]
  _ = _ := by rw [integral_const_mul, integral_exp_neg_Ioi, ← exp_add]; congr 1; ring

theorem OMA.solution : type_of% @OMA.S_mo_446665.main := by
 intro s K ξ b hs hK hξ
 let k := log (K/s); let x := fun t : ℝ => (k-b*t)/(ξ*sqrt t); let c := 1 / sqrt (2*Real.pi)
 have hc : 0 < c := by dsimp [c]; positivity
 have hk : 0 < k := log_pos ((one_lt_div hs).2 hK)
 have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have hn : Tendsto (fun t : ℝ => k-b*t) (𝓝[>] 0) (𝓝 k) := by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht : Tendsto (fun t : ℝ => b*t) _ _)
 have hd : Tendsto (fun t : ℝ => ξ*sqrt t) (𝓝[>] 0) (𝓝 0) := by
  have hsqr : Tendsto (fun t : ℝ => sqrt t) (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp ht
  simpa using (tendsto_const_nhds.mul hsqr : Tendsto (fun t : ℝ => ξ * sqrt t) _ _)
 have hd' : Tendsto (fun t : ℝ => ξ*sqrt t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd, by filter_upwards [self_mem_nhdsWithin] with t ht' using mul_pos hξ (sqrt_pos.2 ht')⟩
 have hlarge : Tendsto x (𝓝[>] 0) atTop := by simpa [x,div_eq_mul_inv] using hn.pos_mul_atTop hk (tendsto_inv_nhdsGT_zero.comp hd')
 have lim (a : ℝ) : Tendsto (fun t : ℝ => ξ^2*t * (log c - (x t+a)^2/2)) (𝓝[>] 0) (𝓝 (-k^2/2)) := by
  have h : Tendsto (fun t : ℝ => ξ^2*t*log c - ((k-b*t)+ξ*sqrt t*a)^2/2) (𝓝[>] 0) (𝓝 (-k^2/2)) := by
   have h1 : Tendsto (fun t : ℝ => ξ^2*t*log c) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_const_nhds.mul ht).mul tendsto_const_nhds
   have h2 : Tendsto (fun t : ℝ => ((k-b*t)+ξ*sqrt t*a)^2/2) (𝓝[>] 0) (𝓝 (k^2/2)) := by simpa using ((hn.add (hd.mul_const a)).pow 2).div_const 2
   simpa [neg_div] using h1.sub h2
  apply Tendsto.congr' _ h
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  have he : ξ^2*t = (ξ*sqrt t)^2 := by rw [mul_pow,sq_sqrt hp.le]
  rw [he]; dsimp [x]; field_simp [ne_of_gt hξ, ne_of_gt (sqrt_pos.2 hp)] <;> ring
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim 1) (lim 0)
 · filter_upwards [hlarge.eventually_ge_atTop 1, self_mem_nhdsWithin] with t hx ht'
   apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (le_of_lt ht'))
   have h := log_le_log (mul_pos hc (exp_pos _)) (mul_le_mul_of_nonneg_left (bounds _ hx) hc.le)
   rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h
   simpa [tail, c, x, sub_eq_add_neg, neg_div] using h
 · filter_upwards [hlarge.eventually_ge_atTop 1, self_mem_nhdsWithin] with t hx ht'
   apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (le_of_lt ht'))
   have h := log_le_log (mul_pos hc ((exp_pos _).trans_le (bounds _ hx))) (mul_le_mul_of_nonneg_left (upper _ hx) hc.le)
   rw [log_mul hc.ne' (exp_pos _).ne', log_exp] at h
   simpa [tail, c, x, sub_eq_add_neg, neg_div] using h
