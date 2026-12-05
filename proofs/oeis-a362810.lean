import OMAStatements.S_oeis_a362810
import Mathlib

namespace GammaGrowth
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable def density (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-t) / t)
noncomputable def mu : Measure ℝ := (volume.restrict (Ioi 0)).withDensity density
lemma meas_density : Measurable density := by unfold density; fun_prop

lemma density_mul (s t : ℝ) (ht : 0 < t) :
    (density t).toReal * exp (s * log t) = exp (-t) * t^(s-1) := by
  rw [density,ENNReal.toReal_ofReal (by positivity),rpow_sub_one ht.ne',rpow_def_of_pos ht]
  rw [mul_comm s]; ring

lemma exp_integrable {s : ℝ} (hs : 0 < s) : s ∈ integrableExpSet log mu := by
  change Integrable _ ((volume.restrict (Ioi 0)).withDensity density)
  rw [integrable_withDensity_iff meas_density (by simp [density])]
  apply (GammaIntegral_convergent hs).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (density_mul s t ht).symm.trans (mul_comm _ _)

lemma interior_pos {s : ℝ} (hs : 0 < s) : s ∈ interior (integrableExpSet log mu) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioi_mem_nhds hs) (fun _ ht => exp_integrable ht))

lemma gamma_mgf {s : ℝ} (hs : 0 < s) : Gamma s = mgf log mu s := by
  rw [Gamma_eq_integral hs,mgf,mu,integral_withDensity_eq_integral_toReal_smul meas_density (by simp [density])]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (density_mul s t ht).symm

lemma gamma_deriv {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iteratedDeriv k Gamma s = ∫ t, (log t)^k * exp (s*log t) ∂mu := by
  have he : Gamma =ᶠ[𝓝 s] mgf log mu :=
    Filter.mem_of_superset (Ioi_mem_nhds hs) (fun _ ht => gamma_mgf ht)
  rw [he.iteratedDeriv_eq k,iteratedDeriv_mgf (interior_pos hs)]

lemma even_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ iteratedDeriv (2*n) Gamma s := by
  rw [gamma_deriv hs]
  exact integral_nonneg fun t => mul_nonneg ((even_two_mul n).pow_nonneg _) (exp_pos _).le

lemma point_bound (m y : ℝ) (hm : 0 ≤ m) (n : ℕ) :
    m^(2*n) * (y^(2*n) * exp ((m+1)*y)) ≤
      ((2*n).factorial:ℝ) * (exp y + exp ((2*m+1)*y)) := by
  let k := 2*n
  have hp := Real.pow_div_factorial_le_exp (m*|y|) (mul_nonneg hm (abs_nonneg y)) k
  have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp hp
  have habs : |y|^k = y^k := (even_two_mul n).pow_abs y
  rw [mul_pow,habs] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos ((m+1)*y)).le
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy] at h2
    have h3 : exp (m*y)*exp ((m+1)*y) = exp ((2*m+1)*y) := by rw [← exp_add]; congr 1; ring
    calc
      _ = (m^k*y^k)*exp ((m+1)*y) := by ring
      _ ≤ _ := h2
      _ = (k.factorial:ℝ)*exp ((2*m+1)*y) := by rw [← h3]; ring
      _ ≤ _ := by dsimp [k]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*n).factorial) (exp_pos y).le]
  · rw [abs_of_nonpos (le_of_not_ge hy)] at h2
    have h3 : exp (m*(-y))*exp ((m+1)*y) = exp y := by rw [← exp_add]; congr 1; ring
    calc
      _ = (m^k*y^k)*exp ((m+1)*y) := by ring
      _ ≤ _ := h2
      _ = (k.factorial:ℝ)*exp y := by rw [← h3]; ring
      _ ≤ _ := by dsimp [k]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*n).factorial) (exp_pos ((2*m+1)*y)).le]

end GammaGrowth

namespace GammaGrowth
open Real Set MeasureTheory ProbabilityTheory Filter OMA.S_oeis_a362810
open scoped Topology

lemma derivative_bound (n m : ℕ) :
    (m:ℝ)^(2*n) * iteratedDeriv (2*n) Gamma ((m:ℝ)+1) ≤
      ((2*n).factorial:ℝ) * (1+((2*m).factorial:ℝ)) := by
  let x : ℝ := m+1
  let z : ℝ := 2*m+1
  have hx : 0 < x := by dsimp [x]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have i1 : Integrable (fun t => exp ((1:ℝ)*log t)) mu := exp_integrable (by norm_num : (0:ℝ)<1)
  have iz : Integrable (fun t => exp (z*log t)) mu := exp_integrable hz
  have ix := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (interior_pos hx) (2*n)
  have h := integral_mono (ix.const_mul ((m:ℝ)^(2*n)))
    ((i1.add iz).const_mul ((2*n).factorial:ℝ))
    (fun t => by simpa [x,z] using point_bound (m:ℝ) (log t) (by positivity) n)
  rw [integral_const_mul,integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add i1 iz] at h
  change (m:ℝ)^_ * _ ≤ _ * (mgf log mu 1 + mgf log mu z) at h
  rw [← gamma_mgf (by norm_num : (0:ℝ)<1),← gamma_mgf hz,Gamma_one] at h
  rw [gamma_deriv hx]
  have ez : z = ((2*m:ℕ):ℝ)+1 := by dsimp [z]; push_cast; ring
  rw [ez,Gamma_nat_eq_factorial] at h
  exact h

lemma a_nonneg (n : ℕ) : 0 ≤ a n := by
  apply Int.floor_nonneg.mpr
  apply le_csInf
  · exact ⟨_,1,by norm_num,rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact even_nonneg hs n

lemma a_bound (n m : ℕ) :
    (m:ℝ)^(2*n) * (a n:ℝ) ≤ ((2*n).factorial:ℝ) * (1+((2*m).factorial:ℝ)) := by
  apply le_trans _ (derivative_bound n m)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Int.floor_le _).trans
  exact csInf_le ⟨0,by rintro _ ⟨s,hs,rfl⟩; exact even_nonneg hs n⟩
    ⟨(m:ℝ)+1,show 0 < (m:ℝ)+1 by positivity,rfl⟩

lemma majorant (n m b : ℕ) (hm : 0 < m) (hn : 2*n ≤ b*m) :
    (a n:ℝ) ≤ (b:ℝ)^(2*n) * (1+((2*m).factorial:ℝ)) := by
  have hfac : ((2*n).factorial:ℝ) ≤ ((b:ℝ)*m)^(2*n) := by
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _)
  have h := (a_bound n m).trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  rw [mul_pow] at h
  apply le_of_mul_le_mul_left (a := (m:ℝ)^(2*n)) _ (by positivity)
  calc
    _ ≤ _ := h
    _ = _ := by ring

end GammaGrowth

namespace GammaGrowth
open Real Set Filter OMA.S_oeis_a362810
open scoped Topology

lemma power_factorial (k c : ℕ) : k.factorial^c ≤ (k*c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add (k*c) k))

/-- An arbitrary fixed power of the minimum grows at most as fast as the square of n!. -/
lemma eventually_power (c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ)^c ≤ (n.factorial:ℝ)^2 := by
  let b : ℕ := 8*c
  let U : ℝ := 2*(b:ℝ)^2
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (U^c)).eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hlim,eventually_ge_atTop (4*c)] with n hbig hn
  have hpow : (U^c)^n ≤ (n.factorial:ℝ) := by
    exact ((div_lt_iff₀ (by positivity)).mp hbig).le.trans_eq (one_mul _)
  let m := n/(4*c)+1
  have hm : 0 < m := Nat.succ_pos _
  have hdiv : n < 4*c*m := Nat.lt_mul_div_succ _ (by positivity)
  have hsmall : 2*m*c ≤ n := by
    have h := Nat.div_mul_le_self n (4*c)
    dsimp [m]
    nlinarith
  have h1 := majorant n m b hm (by dsimp [b]; nlinarith)
  have hf : 1 ≤ ((2*m).factorial:ℝ) := by exact_mod_cast (2*m).factorial_pos
  have h2 : (2:ℝ) ≤ 2^n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n by omega))
  have hb : (a n:ℝ) ≤ U^n * ((2*m).factorial:ℝ) := by
    dsimp [U]; rw [mul_pow,← pow_mul]
    calc
      _ ≤ _ := h1
      _ ≤ (b:ℝ)^(2*n) * (2 * ((2*m).factorial:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (b:ℝ)^(2*n) * (2^n * ((2*m).factorial:ℝ)) := by gcongr
      _ = _ := by ring
  have h3 : (((2*m).factorial:ℝ))^c ≤ (n.factorial:ℝ) := by
    exact_mod_cast (power_factorial (2*m) c).trans (Nat.factorial_le hsmall)
  calc
    _ ≤ (U^n * ((2*m).factorial:ℝ))^c := pow_le_pow_left₀ (by exact_mod_cast a_nonneg n) hb c
    _ = (U^c)^n * ((2*m).factorial:ℝ)^c := by rw [mul_pow,pow_right_comm]
    _ ≤ (n.factorial:ℝ) * n.factorial := mul_le_mul hpow h3 (by positivity) (by positivity)
    _ = _ := by ring

theorem limit_zero :
    Tendsto (fun n : ℕ => log (a n:ℝ) / log (n.factorial:ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt (2/ε)
  have hc' : 0 < c := by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<2/ε) hc)
  filter_upwards [eventually_power c hc',eventually_ge_atTop 2] with n hn hn₂
  have hf : 0 < log (n.factorial:ℝ) := log_pos (by exact_mod_cast (Nat.one_lt_factorial.mpr hn₂))
  have ha := a_nonneg n
  by_cases hzero : a n = 0
  · simpa [hzero] using hε
  have hap : (0:ℝ)<a n := by exact_mod_cast (show 0<a n by omega)
  have hl : 0 ≤ log (a n:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ a n by omega))
  have h := log_le_log (pow_pos hap c) hn
  rw [log_pow,log_pow] at h
  have he : 2 < (c:ℝ)*ε := (div_lt_iff₀ hε).mp hc
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hl hf.le),div_lt_iff₀ hf]
  have hb := mul_lt_mul_of_pos_right he hf
  have hcR : (0:ℝ)<c := by exact_mod_cast hc'
  apply lt_of_mul_lt_mul_left (a := (c:ℝ)) _ hcR.le
  push_cast at h
  nlinarith

end GammaGrowth

theorem OMA.solution : type_of% @OMA.S_oeis_a362810.main :=
  ⟨0,by norm_num,GammaGrowth.limit_zero⟩
