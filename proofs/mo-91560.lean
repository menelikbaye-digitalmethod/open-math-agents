import OMAStatements.S_mo_91560
import Mathlib
open Filter MeasureTheory Polynomial
open OMA.S_mo_91560
private noncomputable def L (x : ℝ) := Real.log (max 1 |x|)
private noncomputable def V (x : ℝ) := 2 * L x + Real.sqrt (L x)
private theorem hL : Tendsto L (comap abs atTop) atTop := by
 apply Real.tendsto_log_atTop.comp
 exact tendsto_atTop_mono (fun x => le_max_right 1 |x|) tendsto_comap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91560.main) := by
 intro h
 have hc : Continuous V := by
  unfold V L
  fun_prop (disch := intro x; exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
 have hg : Tendsto (fun x => V x - 2*Real.log |x|) (comap abs atTop) atTop := by
  apply (Real.tendsto_sqrt_atTop.comp hL).congr'
  filter_upwards [(tendsto_comap : Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop).eventually_ge_atTop 1] with x hx
  simp [V,L,max_eq_right hx]
 obtain ⟨e,M,he,hN⟩ := h V hc hg
 obtain ⟨N,hN,hpos⟩ := (hN.and (eventually_ge_atTop 1)).exists
 obtain ⟨P,a,b,hk⟩ := hN
 have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
 have hw := (hk N (by simp [hN0, he.le])).1
 let p := P (N+1)
 have hd : p.natDegree = N+1 := hw.1 _ le_rfl
 have hI := (hw.2 (N+1) le_rfl (N+1) le_rfl).1
 change Integrable (fun x => p.eval x * p.eval x * Real.exp (-(N:ℝ)*V x)) at hI
 have hp : p ≠ 0 := by intro h; simp [h] at hd
 have hlead := p.isEquivalent_atTop_lead.symm.isBigO
 obtain ⟨c,hc,hh⟩ := hlead.exists_pos
 have ht : Tendsto L atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun x => le_max_right 1 |x|) tendsto_abs_atTop_atTop
 have hb : ∀ᶠ x : ℝ in atTop, (|p.leadingCoeff|/c)^2 ≤ p.eval x * p.eval x * Real.exp (-(N:ℝ)*V x) := by
  filter_upwards [hh.bound, ht.eventually_ge_atTop ((N:ℝ)^2), eventually_ge_atTop (1:ℝ)] with x hx hlog hx1
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ L x := (sq_nonneg (N:ℝ)).trans hlog
  have hs := Real.sq_sqrt hlog0
  have hn0 : (N:ℝ) ≤ Real.sqrt (L x) := by
   by_contra! hn
   nlinarith [mul_self_lt_mul_self (Real.sqrt_nonneg (L x)) hn]
  have hn := mul_le_mul_of_nonneg_right hn0 (Real.sqrt_nonneg (L x))
  have hv : (N:ℝ)*V x ≤ (2*(N+1:ℝ))*Real.log x := by
   unfold V
   have : L x = Real.log x := by simp [L,abs_of_pos hx0, max_eq_right hx1]
   rw [←this]
   nlinarith
  have hpow : Real.exp ((2*(N+1:ℝ))*Real.log x) = (x^(N+1))^2 := by
   rw [show (2*(N+1:ℝ))*Real.log x = (2:ℕ) * (((N+1:ℕ):ℝ) * Real.log x) by push_cast; ring, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx0]
  have hnorm : |p.leadingCoeff| * x^(N+1) ≤ c * |p.eval x| := by
   simpa [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hx0,hd] using hx
  have hh' : |p.leadingCoeff| / c * x^(N+1) ≤ |p.eval x| := by
   rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c]; exact hnorm
  rw [neg_mul,Real.exp_neg, ←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  calc
   _ ≤ (|p.leadingCoeff|/c)^2 * (x^(N+1))^2 := mul_le_mul_of_nonneg_left (hpow ▸ Real.exp_le_exp.mpr hv) (sq_nonneg _)
   _ ≤ _ := by
    rw [←mul_pow]
    nlinarith [sq_abs (p.eval x), (sq_le_sq₀ (by positivity : 0 ≤ |p.leadingCoeff|/c*x^(N+1)) (abs_nonneg (p.eval x))).mpr hh']
 obtain ⟨R,hR⟩ := eventually_atTop.mp hb
 have hconst : IntegrableOn (fun _ : ℝ => (|p.leadingCoeff|/c)^2) (Set.Ioi R) := by
  apply hI.integrableOn.mono' aestronglyMeasurable_const
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|p.leadingCoeff| / c))]
  exact hR x hx.le
 simpa [integrableOn_const_iff, hp,Polynomial.leadingCoeff_eq_zero, ne_of_gt hc] using hconst
